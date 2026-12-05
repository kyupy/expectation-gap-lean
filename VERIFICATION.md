# Verification: A 0–2 norm gap for conditional expectations

Both `ExpectationGap.Theorem.ordinary` and `ExpectationGap.Theorem.normal`
passed Lean 4.36.0 and independent NanoDa 0.4.17 replay. Lean reported
exactly `propext`, `Classical.choice`, and `Quot.sound` for each theorem.
NanoDa checked 68,888 declarations with the same strict allowlist.

A fresh output tree was used to rebuild all 294 selected source modules
(241 project, 43 Hilbert6 and 10 ATLAS). An interrupted run was resumed
from hash-verified successful checkpoints; the interrupted module and
the final endpoint were compiled before rerunning the audits. The replay
uses pinned, prepared Mathlib and Lean dependency objects as inputs.
It is not a from-source rebuild of all Mathlib or the Lean toolchain.

- Archive SHA-256: `d4e732c01c036ccee3f4314a1d88ebb726df2c148322dcd3030304f98e8dc1da`
- Public source manifest SHA-256: `1351a43fb3d69a7124c472d2c9b380d664797363e7c900ec25f23823be558589`
- Joint exported declarations SHA-256: `a01e4c72e1cfc8efd9f818cf5f5326825af7f778b220f8250fa2d5ec14284f66`
- Joint export size: 608,917,410 bytes

The ordinary theorem applies to an injective unital *-homomorphism
from a concrete von Neumann algebra into a unital C*-algebra. The normal
theorem covers concrete inclusions on a common Hilbert space and requires
ultraweak continuity. These checks concern the formal statements and
proofs; they do not establish mathematical novelty or priority.

## Replay this archive

Unpack the ZIP into a fresh source directory. Follow its
`REPLAY-FINAL.md`, supplying the detached `PUBLIC-TREE.json` as
`--project-mirror-manifest` and the source snapshot ID
`d92880f756c49125248f8fabfd04fff0969d3c70` as `--project-commit`.
The snapshot is a parentless identity for the archived files; the
compiled project module blobs and dependency pins are identical.
No GitHub publication is implied by this ID.
