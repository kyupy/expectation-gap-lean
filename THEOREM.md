# A 0–2 norm gap for conditional expectations

Let P be a concrete von Neumann algebra and j: P → A an injective unital *-homomorphism into a unital C*-algebra. For bounded unital complex-linear maps T: A → P, consider the operator-norm defect ‖Tj − idₚ‖ and the symmetry defect sup ‖T(j(u)) − u‖, over self-adjoint unitaries u ∈ P. Neither positivity nor contractivity is assumed of T.

The minimum of either defect is 0 if a conditional expectation onto j(P) exists, and 2 otherwise. Both minima are attained. For an inclusion of concrete von Neumann algebras P ⊆ N on a common Hilbert space, the same dichotomies hold with both testers and expectations required to be ultraweakly continuous.

A conditional expectation here is a completely positive P-bimodular retraction E: A → P with Ej = idₚ. Faithfulness is not required.

Lean declarations: [ExpectationGap.Theorem.ordinary and ExpectationGap.Theorem.normal](https://github.com/kyupy/expectation-gap-lean/blob/0990fefa0ca244dd21d371b2b06374a4bb15f598/mathlib-port/ExpectationGapTheorem.lean). [Proof guide](https://github.com/kyupy/expectation-gap-lean/blob/main/PROOF-GUIDE.md) · [Verification](https://github.com/kyupy/expectation-gap-lean/blob/main/VERIFICATION.md) · [DOI: 10.5281/zenodo.24856654](https://doi.org/10.5281/zenodo.24856654).
