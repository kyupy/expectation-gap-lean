# Why the conditional-expectation defect jumps from 0 to 2

[Exact Lean statement](mathlib-port/ExpectationGapTheorem.lean) · [Verification](VERIFICATION.md) · [Archive DOI: 10.5281/zenodo.24856654](https://doi.org/10.5281/zenodo.24856654)

## The statement

Let P be a concrete von Neumann algebra and j: P → A an injective unital *-homomorphism into a unital C*-algebra. A tester is any bounded, complex-linear unital map T: A → P. It is not assumed positive, completely positive, contractive, or a bimodule map.

The operator-norm defect is the norm of Tj − id on the complex unit ball of P. The symmetry defect takes the supremum of ‖T(j(u)) − u‖ only over self-adjoint unitaries u in P. For either test, the attained minimum is 0 if there is a conditional expectation onto j(P), and 2 otherwise. For a concrete inclusion on one Hilbert space, the same result holds if both testers and expectations must be ultraweakly continuous.

## Why 2 is the threshold

A conditional expectation is itself an exact tester, so it attains 0. At the other end, choose a state ω of A. The unital scalar map x ↦ ω(x)1 has operator-norm defect at most 2: both ω(x)1 and x have norm at most 1 on the unit ball after restriction to the included algebra. In a nonzero concrete normal setting, take a vector state to make the scalar tester normal. This supplies the upper bound and explains why 2 is attainable once smaller values are ruled out.

The hard implication is that a single tester with symmetry defect strictly below 2 forces an expectation. The symmetry test is enough here; it is not being identified with the operator norm. Since each self-adjoint unitary belongs to the unit ball, the operator-norm defect dominates the symmetry defect. Thus the strict symmetry threshold also proves the corresponding operator-norm threshold. The [endpoint assembly](mathlib-port/ExpectationGapAssembly.lean) separates this argument from the analytic work.

## Getting from an approximate tester to an expectation

First work with a literal inclusion P ⊆ N and a normal tester. The proof is local in projections of P. One transfers the tester to a projection corner without increasing the relevant defect, applying unitality in the corner's own unit. The aim is to find a normally expected nonzero subcorner under every nonzero residual projection. This is weaker than demanding that every corner already be expected, and it is what the gluing argument needs.

There are two local routes. In a finite corner with a faithful normal state, the proof first obtains a normal tracial state: a weak isometric fixed point is taken in a conjugation hull that stays in the predual. The finite-cut argument then extracts an expected subcorner. The [finite trace construction](mathlib-port/ActualFiniteNormalTrace.lean) and [finite tester bridge](mathlib-port/MixedFiniteTester.lean) are separate steps.

On a properly infinite cut, two isometries with orthogonal ranges enter the symmetry-defect argument. Writing δ for half the symmetry defect, this step produces a normal Hermitian bimodule map B with central unit value bounded below by (1−δ)1. Since δ < 1, B(1) is invertible. Normalizing by it fixes the range. The resulting retraction need not be positive; that is an intermediate output, not the desired expectation. A separate localization argument upgrades it on an expected nonzero subcorner. See [central normalization](mathlib-port/ProperlyInfiniteBimoduleRetraction.lean) and [local expectation](mathlib-port/ProperlyInfiniteLocalExpectation.lean). The [mixed local step](mathlib-port/MixedLocalNormalResult.lean) puts both routes into the same expected-subcorner statement; the normal threshold assembles these local expectations globally.

For the ordinary C*-algebra inclusion, the proof does not assume the original tester is normal. It uses represented von Neumann envelopes, a projection corner realizing the concrete range, and [defect-preserving transfer](mathlib-port/OrdinaryCornerDefectTransfer.lean). The operation preserves the symmetry estimate separately from the complex unit-ball estimate. Applying the normal result in the corner and transporting the expectation back gives the ordinary implication.

## Correspondence with the Lean definitions

- A bounded complex-linear tester is a continuous complex-linear map; [boundedUnital](mathlib-port/ExpectationGapStatement.lean) adds only T(1) = 1.
- The two formulas are [opDefect and symDefect](mathlib-port/ExpectationGapStatement.lean). In the latter, Lean encodes a symmetry by u* = u and u² = 1.
- [IsExpectation](mathlib-port/ExpectationGapStatement.lean) means completely positive, fixes the image of the included algebra, and is a bimodule map. It has no faithfulness requirement.
- [HasDichotomy](mathlib-port/ExpectationGapStatement.lean) uses `IsLeast`, which asserts both attainment and a lower bound, and applies the same admissibility predicate to testers and expectations. [Theorem.ordinary and Theorem.normal](mathlib-port/ExpectationGapTheorem.lean) instantiate it with no extra condition and with genuine ultraweak continuity, respectively.

The practical proof idea is to aim for a local expectation wherever a projection remains, rather than to force positivity of a global approximate retraction. The fixed point, normalization, and gluing play different roles; the [verification report](VERIFICATION.md) identifies the two final declarations checked in Lean 4.36.0 and independent NanoDa 0.4.17.

**Citation:** kyupy (2026), *A 0–2 norm gap for conditional expectations: Lean 4 formalization*, v1.0.0. [10.5281/zenodo.24856654](https://doi.org/10.5281/zenodo.24856654).
