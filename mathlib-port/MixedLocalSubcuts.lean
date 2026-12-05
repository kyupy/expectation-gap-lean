import MixedExpectedCutGeometry

/-! A local branch need only produce a smaller expected projection. -/
noncomputable section
namespace ExpectationGap.MixedLocalSubcuts
open Candidate2AlgebraCorner ProjectionCornerCases SigmaFiniteProjectionCorner InfiniteProjectionCorner
open MixedExpectedCutGeometry
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
  (i : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

def SomeExpected : Prop :=
  ∃ (p : P.toStarSubalgebra) (hp : IsStarProjection p), p ≠ 0 ∧ ExpectedCut N P i p hp

theorem some_of_below (z : P.toStarSubalgebra) (h : ExpectedBelow N P i z) : SomeExpected N P i := by
  obtain ⟨p, hp, h0, -, he⟩ := h
  exact ⟨p, hp, h0, he⟩

theorem below_of_below {z p : P.toStarSubalgebra} (hp : z*p = p) (h : ExpectedBelow N P i p) :
    ExpectedBelow N P i z := by
  obtain ⟨q, hq, h0, hpq, he⟩ := h
  have hzq : z*q=q := (congrArg (z*·) hpq.symm).trans ((mul_assoc z p q).symm.trans
    ((congrArg (·*q) hp).trans hpq))
  exact ⟨q, hq, h0, hzq, he⟩

theorem below_all_of_subcases
    (hf : ∀ (p : P.toStarSubalgebra) (hp : IsStarProjection p),
      IsFinite P p.val → HasFaithfulNormalState (corner P p hp) → ExpectedBelow N P i p)
    (hu : ∀ (p : P.toStarSubalgebra) (hp : IsStarProjection p), p ≠ 0 →
      ∀ u v : (corner P p hp).toStarSubalgebra, star u*u=1 → star v*v=1 → star v*u=0 → ExpectedBelow N P i p)
    (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hz0 : z ≠ 0) : ExpectedBelow N P i z := by
  obtain ⟨p, hp, hp0, hzp, h⟩ := exists_recognizable_corner P z hz hz0
  apply below_of_below N P i hzp
  rcases h with ⟨hfin, hσ⟩ | ⟨u, v, h₁, h₂, h₃⟩
  · exact hf p hp hfin hσ
  · exact hu p hp hp0 u v h₁ h₂ h₃

theorem unit_ne_zero (p : P.toStarSubalgebra) (hp : IsStarProjection p) (h0 : p ≠ 0) :
    (1 : (corner P p hp).toStarSubalgebra) ≠ 0 :=
  fun he => h0 ((embedding_unit P p hp).symm.trans ((congrArg (embedding P p hp) he).trans
    (map_zero (embedding P p hp))))
end ExpectationGap.MixedLocalSubcuts
