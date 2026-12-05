#!/usr/bin/env python3
"""Rebuild the exact dependency closure of ExpectationGapTheorem and audit its two roots."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PINS = {
    "Mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "Hilbert6": "b1bc02f634726961ebab1aafb8e6b5daa2e9bb62",
    "ATLAS": "cf84f8f77efb1692ba082440c440d0841367ca66",
}
TOOLCHAIN = "leanprover/lean4:v4.36.0"
ENDPOINT = "ExpectationGapTheorem"
ROOTS = ("ExpectationGap.Theorem.normal", "ExpectationGap.Theorem.ordinary")
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
FULL_SHA = re.compile(r"[a-f0-9]{40}\Z")
# Audited closure uses ordinary ASCII modules, including qualified names.
MODULE = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
HEADER_WS = re.compile(r"\s*")
IMPORT_START = re.compile(r"(?:(?:public\s+)?(?:meta\s+)?import)\b")
IMPORT_DECL = re.compile(rf"(?:(?:public\s+)?(?:meta\s+)?import)\s+(?:all\s+)?({MODULE})(?=\s|\Z)")
NANODA_OK = re.compile(r"Checked\s+([1-9]\d*)\s+declarations with no typechecker errors")


class ReplayError(Exception):
    pass


def tokenize_header(text: str) -> str:
    """Erase Lean line comments and nested block comments, preserving separators."""
    out = []
    i = 0
    while i < len(text):
        if text.startswith("--", i):
            k = text.find("\n", i)
            out.append("\n")
            i = len(text) if k < 0 else k + 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            out.append(" ")
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            if depth:
                raise ReplayError("unterminated Lean block comment")
        elif text[i] == '"':
            # Stop before command string literals rather than stripping their contents.
            return "".join(out) + text[i:]
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def imports(text: str) -> tuple[str, ...]:
    text = tokenize_header(text.removeprefix("\ufeff"))
    i = HEADER_WS.match(text).end()
    for special in ("module", "prelude"):
        m = re.compile(rf"{special}(?=\s|\Z)\s*").match(text, i)
        if m:
            i = m.end()
    found = []
    while IMPORT_START.match(text, i):
        m = IMPORT_DECL.match(text, i)
        if not m:
            raise ReplayError(f"unsupported or malformed Lean import near {text[i:i+90]!r}")
        found.append(m[1])
        i = HEADER_WS.match(text, m.end()).end()
    return tuple(found)


def capture(argv, *, cwd=None, env=None, data=None) -> bytes:
    p = subprocess.run(argv, cwd=cwd, env=env, input=data, capture_output=True, check=False)
    if p.returncode:
        raise ReplayError(f"{argv[0]} exited {p.returncode}: {p.stderr.decode(errors='replace').strip()}")
    return p.stdout


def git(repo: Path, *args: str) -> bytes:
    env = {k: v for k, v in os.environ.items() if k not in (
        "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "GIT_NAMESPACE"
    )}
    return capture(["git", "--no-replace-objects", "-C", str(repo), *args], env=env)


def require_commit(repo: Path, revision: str, *, at_head=False, clean=False) -> None:
    if not FULL_SHA.fullmatch(revision):
        raise ReplayError(f"use a full lowercase Git commit SHA, got {revision!r}")
    top = Path(os.fsdecode(git(repo, "rev-parse", "--show-toplevel").rstrip(b"\n"))).resolve()
    if top != repo.resolve():
        raise ReplayError(f"{repo}: expected a Git checkout root, found {top}")
    actual = git(repo, "rev-parse", "--verify", f"{revision}^{{commit}}").decode().strip()
    if actual != revision:
        raise ReplayError(f"{repo}: expected commit {revision}, found {actual}")
    if at_head and git(repo, "rev-parse", "HEAD").decode().strip() != revision:
        raise ReplayError(f"{repo}: check out exact commit {revision}")
    if clean and git(repo, "status", "--porcelain", "--untracked-files=all").strip():
        raise ReplayError(f"{repo}: source checkout has tracked or unignored untracked changes")


def entries(repo: Path, revision: str) -> dict[str, str]:
    """Return tracked regular Lean files and their Git object IDs."""
    table = {}
    for row in git(repo, "ls-tree", "-rz", "--full-tree", revision).split(b"\0"):
        if not row:
            continue
        meta, path_bytes = row.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        path = os.fsdecode(path_bytes)
        if path.endswith(".lean") and mode in {"100644", "100755"} and kind == "blob":
            table[path] = oid
    return table



def git_hash(kind: str, body: bytes) -> str:
    return hashlib.sha1(f"{kind} {len(body)}\0".encode() + body).hexdigest()


def mirror_index(manifest: Path, revision: str, *, require_full: bool = True) -> tuple[dict[str, str], dict]:
    """Validate the full remote tree metadata before selecting mirrored Lean files."""
    data = json.loads(manifest.read_text(encoding="utf-8"))
    tree = data.get("tree")
    if not FULL_SHA.fullmatch(revision) or data.get("commit") != revision:
        raise ReplayError(f"mirror manifest remote commit does not match requested revision {revision}")
    if not isinstance(tree, str) or not FULL_SHA.fullmatch(tree) or data.get("truncated") is not False:
        raise ReplayError("mirror manifest requires a complete, untruncated SHA-1 Git tree")
    opened = data.get("opened_trees")
    if opened is not None and (require_full or not isinstance(opened, list)
                               or not all(isinstance(n, str) for n in opened) or "" not in opened
                               or len(set(opened)) != len(opened)):
        raise ReplayError("a scoped mirror needs unique opened tree paths including the root")
    opened_set = set(opened) if opened is not None else None
    by_path = {}
    children = {"": []}
    kinds = {"100644": "blob", "100755": "blob", "120000": "blob", "160000": "commit", "040000": "tree"}
    for e in data["entries"]:
        path, oid, mode, kind = (e[k] for k in ("path", "sha", "mode", "type"))
        if (any(part in ("", ".", "..") for part in path.split("/"))
                or "\0" in path or path in by_path or not FULL_SHA.fullmatch(oid)
                or kinds.get(mode) != kind):
            raise ReplayError(f"invalid Git tree entry: {path!r}")
        by_path[path] = e
        parent, _, basename = path.rpartition("/")
        if opened_set is not None and parent not in opened_set:
            raise ReplayError(f"supplied children of unopened tree {parent!r}")
        name = basename.encode("utf-8")
        key = name + (b"/" if kind == "tree" else b"")
        children.setdefault(parent, []).append((key, mode.lstrip("0").encode() + b" " + name + b"\0" + bytes.fromhex(oid)))
        if kind == "tree" and (opened_set is None or path in opened_set):
            children.setdefault(path, [])
    if opened_set is not None and children.keys() != opened_set:
        raise ReplayError("opened tree paths do not match supplied entries")
    for path, items in children.items():
        expected = tree if not path else by_path.get(path, {}).get("sha")
        computed = git_hash("tree", b"".join(v for _, v in sorted(items)))
        if expected != computed or (path and by_path[path]["type"] != "tree"):
            raise ReplayError(f"mirror metadata Git tree hash mismatch at {path or '.'}")
    lean = {path: e["sha"] for path, e in by_path.items()
            if e["mode"] in {"100644", "100755"} and path.endswith(".lean")}
    info = {"repository": data.get("repository"), "commit": revision, "tree": tree}
    if opened is not None:
        info["opened_tree_paths"] = sorted(opened)
    return lean, info

def project_module(path: str) -> str | None:
    # Committed legacy layout: the first two roots contain bare module imports.
    for prefix in ("mathlib-port/hilbert6/", "mathlib-port/"):
        if path.startswith(prefix):
            path = path[len(prefix):]
            break
    return path[:-5] if "/" not in path else None


def upstream_module(path: str, prefix: str) -> str | None:
    if path == prefix + ".lean" or path.startswith(prefix + "/"):
        return path[:-5].replace("/", ".")
    return None


@dataclass(frozen=True)
class Source:
    name: str
    origin: str
    repo: Path
    path: str
    oid: str
    mirrored: bool = False

    def read(self) -> bytes:
        if not self.mirrored:
            return git(self.repo, "cat-file", "blob", self.oid)
        p = self.repo / self.path
        if p.resolve() != p or not p.is_file():
            raise ReplayError(f"missing regular mirrored source at {self.path}")
        result = p.read_bytes()
        if git_hash("blob", result) != self.oid:
            raise ReplayError(f"remote Git blob hash mismatch at {self.path}")
        return result


def source_index(project: Path, rev: str, hilbert6: Path, atlas: Path,
                 manifests: dict[str, Path | None]) -> tuple[dict[str, Source], dict]:
    index = {}
    mirror_info = {}
    for family, repo, sha, resolve in (
        ("project", project, rev, project_module),
        ("Hilbert6", hilbert6, PINS["Hilbert6"], lambda p: upstream_module(p, "Hilbert6")),
        ("ATLAS", atlas, PINS["ATLAS"], lambda p: upstream_module(p, "MathlibExt")),
    ):
        manifest = manifests.get(family)
        mirrored = manifest is not None
        if manifest is not None:
            path_table, proof = mirror_index(manifest, sha, require_full=(family == "project"))
            mirror_info[family] = {"kind": "verified_mirror", **proof}
        else:
            require_commit(repo, sha)
            path_table = entries(repo, sha)
            mirror_info[family] = {"kind": "git_checkout", "commit": sha}
        for path, oid in path_table.items():
            name = resolve(path)
            if name is None or not re.fullmatch(MODULE, name):
                continue
            if name in index:
                other = index[name]
                raise ReplayError(f"duplicate module {name}: {other.origin}:{other.path} and {family}:{path}")
            index[name] = Source(name, family, repo, path, oid, mirrored)
    if ENDPOINT not in index or index[ENDPOINT].origin != "project":
        raise ReplayError(f"private commit {rev} does not contain the required endpoint {ENDPOINT}.lean")
    return index, mirror_info


def resolve_closure(root: str, import_of, classify_external) -> tuple[list[str], dict[str, list[str]]]:
    stack, ordered, seen = [], [], set()
    external: dict[str, set[str]] = {}
    missing: dict[str, set[str]] = {}

    def visit(name, parent):
        if name in stack:
            raise ReplayError("cyclic imports: " + " -> ".join(stack + [name]))
        if name in seen:
            return
        deps = import_of(name)
        if deps is None:
            table = external if classify_external(name) else missing
            table.setdefault(name, set()).add(parent)
            return
        stack.append(name)
        for dep in deps:
            visit(dep, name)
        stack.pop()
        seen.add(name)
        ordered.append(name)

    visit(root, "<entry>")
    if missing:
        raise ReplayError("missing source modules:\n" + "\n".join(
            f"  {name} (imported by {', '.join(sorted(parents))})"
            for name, parents in sorted(missing.items())
        ))
    return ordered, {m: sorted(p) for m, p in sorted(external.items())}


def mathlib_setup(mathlib: Path) -> tuple[set[str], list[tuple[Path, str]], Path]:
    commit = PINS["Mathlib"]
    require_commit(mathlib, commit, at_head=True, clean=True)
    if git(mathlib, "show", f"{commit}:lean-toolchain").decode().strip() != TOOLCHAIN:
        raise ReplayError("Mathlib lean-toolchain does not match replay pin")
    manifest = json.loads(git(mathlib, "show", f"{commit}:lake-manifest.json"))
    external_sources = {name for p in entries(mathlib, commit)
                        if (name := upstream_module(p, "Mathlib"))}
    packages_dir = mathlib / manifest["packagesDir"]
    packages = []
    for p in manifest["packages"]:
        name, rev = p["name"], p["rev"]
        if not re.fullmatch(MODULE, name) or Path(name).name != name:
            raise ReplayError(f"unsupported dependency directory {name!r}")
        if p.get("type") != "git" or p.get("subDir") is not None:
            raise ReplayError(f"unexpected dependency kind or subdir for {name}")
        packages.append((packages_dir / name, rev))
    return external_sources, packages, mathlib / manifest["lakeDir"] / "build/lib/lean"


def write_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def log_command(argv, path: Path, *, cwd: Path, env, data: bytes | None = None,
                stdout_to: Path | None = None) -> None:
    with path.open("wb") as log:
        if stdout_to is not None:
            with stdout_to.open("wb") as out:
                p = subprocess.run(argv, cwd=cwd, env=env, input=data, stdout=out, stderr=log)
        else:
            p = subprocess.run(argv, cwd=cwd, env=env, input=data, stdout=log, stderr=subprocess.STDOUT)
    if p.returncode:
        raise ReplayError(f"{Path(argv[0]).name} exited {p.returncode}; see {path}")


def axiom_report(text: str) -> dict[str, list[str]]:
    report = {}
    for name in ROOTS:
        pattern = re.compile(r"^'" + re.escape(name)
                             + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])[ \t]*$",
                             re.MULTILINE)
        matches = list(pattern.finditer(text))
        if len(matches) != 1:
            raise ReplayError(f"expected exactly one transitive axiom report for {name}")
        axioms = sorted(set(x.strip() for x in (matches[0][1] or "").split(",") if x.strip()))
        unexpected = set(axioms) - set(AXIOMS)
        if unexpected:
            raise ReplayError(f"nonstandard axiom(s) for {name}: {', '.join(sorted(unexpected))}")
        report[name] = axioms
    return report


def sha256_file(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def module_file(name: str, suffix: str) -> Path:
    return Path(*name.split(".")).with_suffix(suffix)


def run(args) -> None:
    # All project and upstream source reads use exact Git objects, not checkout bytes.
    project, mlib, h6, atlas = map(Path.resolve, (args.project, args.mathlib, args.hilbert6, args.atlas))
    srcs, source_provenance = source_index(project, args.project_commit, h6, atlas, {
        "project": args.project_mirror_manifest,
        "Hilbert6": args.hilbert6_mirror_manifest,
        "ATLAS": args.atlas_mirror_manifest,
    })
    mlmods, packages, ml_olean = mathlib_setup(mlib)
    externals = set(mlmods)
    for repo, rev in packages:
        if not repo.exists():
            raise ReplayError(f"missing pinned Lake dependency checkout: {repo}; provision mathlib first")
        require_commit(repo, rev, at_head=True, clean=True)
        externals.update(path[:-5].replace("/", ".") for path in entries(repo, rev))
    core = ("Init", "Lean", "Std", "Lake")
    data = {}
    def read_imports(name):
        if name not in srcs:
            return None
        source = srcs[name]
        data[name] = source.read()
        try:
            return imports(data[name].decode("utf-8"))
        except ReplayError as ex:
            raise ReplayError(f"{source.origin}:{source.path}: {ex}") from ex

    order, used_ext = resolve_closure(
        ENDPOINT, read_imports, lambda n: n in externals or n.split(".")[0] in core)
    index = [
        {"module": m, "origin": srcs[m].origin, "git_path": srcs[m].path, "git_blob": srcs[m].oid}
        for m in order
    ]
    plan = {
        "project_commit": args.project_commit, "pinned_commits": PINS, "lean_toolchain": TOOLCHAIN,
        "source_provenance": source_provenance,
        "endpoint_module": ENDPOINT, "roots": ROOTS,
        "modules": index, "direct_external_imports": used_ext,
        "lake_dependency_commits": {repo.name: rev for repo, rev in packages},
    }
    if args.plan_only:
        print(json.dumps(plan, indent=2, ensure_ascii=False))
        return

    out, bin_dir = Path.resolve(args.out), Path.resolve(args.toolchain_bin)
    tools = ("lean", "leanexport", "nanoda_bin", "lake") + (("leanchecker",) if args.paranoid else ())
    for tool in tools:
        if not os.access(bin_dir / tool, os.X_OK):
            raise ReplayError(f"missing executable {bin_dir / tool}")
    # Do not inherit ambient Lean/Lake paths or add any working proof directories.
    env = dict(os.environ)
    for key in list(env):
        if key.startswith(("LEAN_", "LAKE_")):
            env.pop(key)
    env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", os.defpath)
    lean, lake = str(bin_dir / "lean"), str(bin_dir / "lake")
    version = capture([lean, "--version"], env=env).decode().strip()
    if not re.search(r"\bversion 4\.36\.0(?:[ ,()]|$)", version):
        raise ReplayError(f"unexpected Lean toolchain: {version}")
    core_lib = Path(capture([lean, "--print-prefix"], env=env).decode().strip()) / "lib/lean"
    # Refuse to mix output with an older run; preserve all evidence on failure.
    try:
        out.mkdir(parents=True, exist_ok=False)
    except FileExistsError:
        raise ReplayError(f"replay output already exists; choose a fresh path: {out}") from None
    src, obj, logs = out / "sources", out / "oleans", out / "logs"
    for d in (src, obj, logs):
        d.mkdir()
    plan["lean_version"] = version
    plan["mathlib_mode"] = args.mathlib_mode
    plan["tool_sha256"] = {tool: sha256_file(bin_dir / tool) for tool in tools}
    write_json(out / "plan.json", plan)
    ml_roots = sorted(n for n in used_ext if n in mlmods)
    package_oleans = [repo / ".lake/build/lib/lean" for repo, _ in packages]
    if args.mathlib_mode == "lake-build":
        dirty_builds = [str(d) for d in [ml_olean, *package_oleans] if next(d.rglob("*.olean"), None)]
        if dirty_builds:
            raise ReplayError("source-only Mathlib build needs fresh build directories: " + ", ".join(dirty_builds))
    if args.mathlib_mode == "official-cache" and ml_roots:
        log_command([lake, "exe", "cache", "get", *ml_roots], logs / "mathlib.log",
                    cwd=mlib, env=env)
    elif args.mathlib_mode == "lake-build" and ml_roots:
        log_command([lake, "build", *("+" + n for n in ml_roots)], logs / "mathlib.log",
                    cwd=mlib, env=env)
    # Verify Lake did not change its source pin set while filling caches.
    require_commit(mlib, PINS["Mathlib"], at_head=True, clean=True)
    for repo, rev in packages:
        require_commit(repo, rev, at_head=True, clean=True)
    libs = [ml_olean, *package_oleans, core_lib]
    bad_ext = [n for n in used_ext if not any((lib / module_file(n, ".olean")).is_file() for lib in libs)]
    if bad_ext:
        raise ReplayError("needed external .olean files missing: " + ", ".join(bad_ext)
                          + "; provision pinned libraries, or use --mathlib-mode official-cache/lake-build")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *libs]))
    for i, name in enumerate(order, 1):
        s = srcs[name]
        src_file, obj_file = src / module_file(name, ".lean"), obj / module_file(name, ".olean")
        src_file.parent.mkdir(parents=True, exist_ok=True)
        obj_file.parent.mkdir(parents=True, exist_ok=True)
        src_file.write_bytes(data[name])
        flags = {
            "project": ["-DwarningAsError=true"],
            "Hilbert6": ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"],
            "ATLAS": [],
        }[s.origin]
        print(f"[{i}/{len(order)}] {s.origin}: {name}", flush=True)
        log_command([lean, "-j", "1", f"--root={src}", *flags, "-o", str(obj_file), str(src_file)],
                    logs / f"{name}.lean.log", cwd=src, env=env)
        if not obj_file.is_file() or not obj_file.stat().st_size:
            raise ReplayError(f"Lean produced no object for {name}")
    audit = "\n".join([f"import {ENDPOINT}", *(f"#print axioms {n}" for n in ROOTS), ""])
    (out / "Audit.lean").write_text(audit, encoding="utf-8")
    log_command([lean, "-j", "1", "-DwarningAsError=true", "--stdin"],
                out / "axioms.log", cwd=out, env=env, data=audit.encode())
    result_axioms = axiom_report((out / "axioms.log").read_text(encoding="utf-8"))
    if args.paranoid:
        log_command([str(bin_dir / "leanchecker"), "--paranoid", ENDPOINT],
                    out / "leanchecker.log", cwd=out, env=env)
    export = out / f"{ENDPOINT}.ndjson"
    log_command([str(bin_dir / "leanexport"), ENDPOINT, "--", *ROOTS], out / "leanexport.log",
                cwd=out, env=env, stdout_to=export)
    if not export.stat().st_size:
        raise ReplayError("leanexport produced an empty export")
    nanoda = out / "nanoda.json"
    write_json(nanoda, {
        "export_file_path": str(export), "use_stdin": False,
        "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True, "num_threads": 1,
        "print_success_message": True, "pp_to_stdout": False,
    })
    log_command([str(bin_dir / "nanoda_bin"), str(nanoda)], out / "nanoda.log", cwd=out, env=env)
    result = NANODA_OK.search((out / "nanoda.log").read_text(encoding="utf-8"))
    if not result:
        raise ReplayError(f"NanoDa did not report a positive number of checked declarations; see {out / 'nanoda.log'}")
    write_json(out / "SUCCESS.json", {
        "project_commit": args.project_commit, "roots": ROOTS, "axioms": result_axioms,
        "rebuilt_module_counts": dict(Counter(srcs[n].origin for n in order)),
        "tool_sha256": plan["tool_sha256"],
        "mathlib_mode": args.mathlib_mode, "nanoda_declarations_checked": int(result[1]),
        "leanexport_bytes": export.stat().st_size, "leanexport_sha256": sha256_file(export),
    })
    print((out / "SUCCESS.json").read_text(), end="")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("project", "mathlib", "hilbert6", "atlas"):
        p.add_argument(f"--{key}", type=Path, required=True, help=(
            f"path to local {key} Git checkout" if key == "mathlib"
            else f"path to local {key} Git checkout or verified source mirror"))
    p.add_argument("--project-commit", required=True, help="full exact private project commit SHA")
    for key in ("project", "hilbert6", "atlas"):
        p.add_argument(f"--{key}-mirror-manifest", type=Path,
                       help=f"use the verified source mirror at --{key} and this remote Git tree manifest")
    p.add_argument("--plan-only", action="store_true", help="validate source closure and print plan (no Lean commands)")
    p.add_argument("--toolchain-bin", type=Path, help="pinned 4.36.0 bin dir containing lean, lake, leanexport and nanoda_bin")
    p.add_argument("--out", type=Path, help="fresh output directory outside inputs")
    p.add_argument("--paranoid", action="store_true", help="also run native leanchecker --paranoid (may be slow)")
    p.add_argument("--mathlib-mode", choices=("prepared", "official-cache", "lake-build"), default="prepared",
                   help="use pre-provisioned Mathlib oleans (default), fetch official cache, or run Lake source targets")
    args = p.parse_args()
    if not args.plan_only and (not args.out or not args.toolchain_bin):
        p.error("--out and --toolchain-bin are required unless using --plan-only")
    if args.out and any(args.out.resolve().is_relative_to(r.resolve())
                        for r in (args.project, args.mathlib, args.hilbert6, args.atlas)):
        p.error("--out must be outside all input checkouts")
    try:
        run(args)
    except (ReplayError, OSError, UnicodeError, ValueError) as ex:
        p.exit(1, f"replay failed: {ex}\n")


if __name__ == "__main__":
    main()
