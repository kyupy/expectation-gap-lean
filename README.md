# A 0–2 norm gap for conditional expectations

The least operator-norm defect of a bounded unital complex-linear approximate retraction onto the embedded von Neumann algebra is 0 if a conditional expectation exists and 2 otherwise. The same dichotomy holds when testing on self-adjoint unitaries, and in the ultraweakly continuous case for concrete inclusions on a common Hilbert space.

**Read online:** [Proof guide](PROOF-GUIDE.md) · [Exact theorem](THEOREM.md) · [Verification](VERIFICATION.md) · [Reproduce](REPLAY-FINAL.md) · [Cite: Zenodo DOI](https://doi.org/10.5281/zenodo.24856654)

**Cite:** kyupy (2026), *A 0–2 norm gap for conditional expectations: Lean 4 formalization*, v1.0.0. [DOI: 10.5281/zenodo.24856654](https://doi.org/10.5281/zenodo.24856654).

Let $P$ be a concrete von Neumann algebra and $j:P\to A$ an injective
unital $*$-homomorphism into a unital C$^*$-algebra. For a bounded
complex-linear unital map $T:A\to P$, define
```math
d_{\mathrm{op}}(T)=\lVert T\circ j-\mathrm{id}_P\rVert_{\mathrm{op}},
\qquad
d_{\mathrm{sym}}(T)=\sup_{u=u^*,\;u^2=1_P}\lVert T(j(u))-u\rVert.
```
No positivity or contractivity is assumed of $T$.

- **Ordinary** (`ExpectationGap.Theorem.ordinary`). The minimum of each
  defect over these maps is $0$ if there is a conditional expectation
  onto $j(P)$, and $2$ otherwise.
- **Normal** (`ExpectationGap.Theorem.normal`). For a literal inclusion
  $P\subseteq N\subseteq B(H)$, with $j$ the inclusion and $A=N$, the
  same conclusion holds with both $T$ and the conditional expectation
  required to be ultraweakly continuous.

Here a conditional expectation is expressed as a completely positive
$P$-bimodular retraction $E:A\to P$ with $E\circ j=\mathrm{id}_P$.
Faithfulness is not required. The Lean statements use `IsLeast`, so the
endpoints are attained, including $2$ in the absence of an expectation.

## Reproduce

See [REPLAY-FINAL.md](REPLAY-FINAL.md) for the exact-source replay with Lean
4.36.0 and the independent NanoDa check of the two exported declarations.
The replay reports the source commit, dependency pins, and transitive
axioms; a verification claim should refer to the resulting audit for
that exact source commit.

## Dependencies and attribution

The replay uses pinned sources from
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842),
[Hilbert6](https://github.com/hilbert6/hilbert6/tree/b1bc02f634726961ebab1aafb8e6b5daa2e9bb62)
for modular theory, and
[ATLAS](https://github.com/facebookresearch/atlas-lean/tree/cf84f8f77efb1692ba082440c440d0841367ca66)
for bicommutant and Kaplansky density results. Credit for these libraries
belongs to their respective contributors. The finite-trace argument
follows [Yeadon’s classical proof](https://doi.org/10.1090/S0002-9904-1971-12708-8).
