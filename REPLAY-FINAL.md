# Replay the endpoint proofs

The replay builds the exact source closure of `ExpectationGapTheorem` and
checks `ExpectationGap.Theorem.normal` and `ExpectationGap.Theorem.ordinary`.
It reads pinned Git blobs or their verified mirror copies. Working edits
and earlier project, Hilbert6, or ATLAS build outputs are not used.

## 1. Prepare the pinned inputs

Use Python 3.11+, Git, and Lean `4.36.0`. For the full replay, supply the
directory containing the actual `lean`, `lake`, `leanexport`, and `nanoda_bin`
executables.

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
  at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with a clean checkout at
  that commit and its exact Lake dependencies from `lake-manifest.json`
  checked out under `.lake/packages`.
- [Hilbert6](https://github.com/hilbert6/hilbert6/tree/b1bc02f634726961ebab1aafb8e6b5daa2e9bb62)
  checkout containing `b1bc02f634726961ebab1aafb8e6b5daa2e9bb62`.
- [ATLAS](https://github.com/facebookresearch/atlas-lean/tree/cf84f8f77efb1692ba082440c440d0841367ca66)
  checkout containing `cf84f8f77efb1692ba082440c440d0841367ca66`.

Use a Git checkout containing the exact project source commit you want
to verify. Use a full commit SHA rather than a branch name. The source
archive variant below works without a project Git checkout.

## 2. Check the source plan

From the directory containing `replay_final.py`:

```sh
python3 replay_final.py \
  --project /path/to/source-checkout --project-commit FULL_SOURCE_COMMIT_SHA \
  --mathlib /path/to/mathlib --hilbert6 /path/to/hilbert6 --atlas /path/to/atlas \
  --plan-only > source-plan.json
```

This checks source identity and resolves dependencies without running
Lean. It lists the repository path and Git blob ID of each module in
the closure. The three project locations (root, `mathlib-port/`, and
`mathlib-port/hilbert6/`) share one Lean module namespace.

### Source-only archive (including a Zenodo deposit)

For an unpacked archive, give its source root as `--project` and add
`--project-mirror-manifest /path/to/PROJECT-TREE.json`. Keep the same
`--project-commit` and upstream pins. Use a manifest matching the exact
source commit being verified. It must record that commit, its root Git
tree SHA, `"truncated": false`, and the complete recursive tree as
`entries` with `path`, `mode`, `type`, and `sha` fields, including directories.
Verify the commit-to-tree binding independently against the canonical
Git repository. The runner recomputes the tree hashes and checks every
required source blob against the manifest. A bare ZIP is not a substitute
for an authenticated manifest or Git checkout.

For Hilbert6 and ATLAS mirrors, the corresponding
`--hilbert6-mirror-manifest` and `--atlas-mirror-manifest` options work
similarly. These upstream mirrors may authenticate only their required
subtrees. Mathlib and its Lake dependencies require Git checkouts.

## 3. Build and check

In the plan command, replace `--plan-only` with
`--toolchain-bin /path/to/lean-4.36.0/bin --out /path/to/fresh-output`.
The output directory must be new and outside the input trees. Choose
the Mathlib mode:

- `prepared` (default, offline): use existing standard build outputs
  from a trusted build or the official cache. The runner checks source
  pins but does not authenticate these prebuilt Mathlib objects.
- `official-cache`: obtain required Mathlib outputs with
  `lake exe cache get`. This may use the network.
- `lake-build`: build required Mathlib targets and dependencies from
  source. Start with fresh, empty Mathlib and package build directories.

The runner builds the project and needed upstream modules, checks the
transitive axioms of both roots in Lean, then exports the two roots and
checks the export independently with NanoDa. Only `propext`,
`Classical.choice`, and `Quot.sound` are allowed. `--paranoid` adds a
native Lean kernel replay and requires `leanchecker`.

A successful run writes `SUCCESS.json` with the source commit, axiom
list, executable and export hashes, and NanoDa declaration count. The
source plan and logs remain in the output directory. Neither the source
archive nor a successful plan-only check attests that both kernels
checked the endpoint. Use a success report for the exact source commit
when reporting verification.
