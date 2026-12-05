import FiniteCornersHaveNormalTrace
import CentralCarrierCoverRow

/-! Local finite/properly-infinite case selection below *each* nonzero
residual projection, using the actual induced corner inclusion throughout. -/
noncomputable section
open scoped Topology ComplexOrder
namespace ExpectationGap.MixedExpectedCutGeometry
open Candidate2AlgebraCorner Candidate2FiniteBranch ProjectionCornerCases
open SigmaFiniteProjectionCorner InfiniteProjectionCorner CarrierAmplification Statement
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
  (i : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

/-- The map targeted by the local argument is a genuinely normal expectation
of these two specific corners. -/
def ExpectedCut (q : P.toStarSubalgebra) (hq : IsStarProjection q) : Prop :=
  ∃ E : (corner N (i q) (hq.map i)).toStarSubalgebra →L[ℂ] (corner P q hq).toStarSubalgebra,
    IsExpectation (inducedCorner N P i q hq) E ∧
      NormalMap (corner N (i q) (hq.map i)) (corner P q hq) E

def ExpectedBelow (z : P.toStarSubalgebra) : Prop :=
  ∃ (q : P.toStarSubalgebra) (hq : IsStarProjection q), q ≠ 0 ∧ z * q = q ∧ ExpectedCut N P i q hq

private theorem mult_below {S : Type*} [Semigroup S] {z p q : S}
    (hp : z*p = p) (hq : p*q = q) : z*q = q :=
  (congrArg (z * ·) hq.symm).trans ((mul_assoc z p q).symm.trans ((congrArg (· * q) hp).trans hq))

/-- The local alternatives have been proved geometrically, with no global
type split: it suffices to supply their expectation-producing maps. -/
theorem expected_below_of_cases
    (hf : ∀ (p : P.toStarSubalgebra) (hp : IsStarProjection p),
      IsFinite P p.val → HasFaithfulNormalState (corner P p hp) → ExpectedBelow N P i p)
    (hu : ∀ (p : P.toStarSubalgebra) (hp : IsStarProjection p)
      (u v : (corner P p hp).toStarSubalgebra), star u*u = 1 → star v*v = 1 → star v*u = 0 →
      ExpectedCut N P i p hp)
    (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hz0 : z ≠ 0) : ExpectedBelow N P i z := by
  obtain ⟨p, hp, hp0, hzp, h⟩ := exists_recognizable_corner P z hz hz0
  rcases h with ⟨hfin, hσ⟩ | ⟨u, v, h₁, h₂, h₃⟩
  · obtain ⟨q, hq, hq0, hpq, hc⟩ := hf p hp hfin hσ
    exact ⟨q, hq, hq0, mult_below hzp hpq, hc⟩
  · exact ⟨p, hp, hp0, hzp, hu p hp u v h₁ h₂ h₃⟩
end ExpectationGap.MixedExpectedCutGeometry
