import FaithfulRetractionCorner
import FaithfulRetractionExpectation

/-! A normal Hermitian bimodule retraction forces a normally expected
nonzero subcorner below every nonzero range projection. Neither a global
faithful normal state nor common global Jordan projections are assumed. -/
noncomputable section
open scoped ComplexOrder Topology
namespace ExpectationGap.FaithfulRetractionLocalization
open Candidate2AlgebraCorner Candidate2FiniteBranch CarrierAmplification FaithfulRetractionCorner
  ConcreteVectorState TwoSidedUniversalAverage SigmaFiniteProjectionCorner Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 900000
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
variable (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
local notation "A" => M.toStarSubalgebra
local notation "B" => P.toStarSubalgebra

/-- Apply the genuine polar-sign theorem while the represented algebras
are still arbitrary; the eventual projection corner is substituted afterward. -/
theorem exists_expected_of_faithful (hφ : HasFaithfulNormalState P)
    (R : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hR : Retraction M P j R) :
    ∃ E, IsExpectation j E ∧ NormalMap M P E := by
  obtain ⟨φ,hφ1,hn,hf⟩ := hφ
  exact FaithfulRetractionExpectation.exists_normal_expectation P M φ hn hf
    (hφ1.trans_ne one_ne_zero) j R hR.normal hR.hermitian hR.left hR.right
    ((congrArg R (map_one j)).symm.trans (hR.fixes 1))

private theorem choose_extra {X : Type*} {Proj Good Beneath : X → Prop}
    {State Expect : ∀ x, Proj x → Prop}
    (h : ∃ x, ∃ hx : Proj x, Good x ∧ Beneath x ∧ State x hx)
    (g : ∀ x hx, State x hx → Expect x hx) :
    ∃ x, ∃ hx : Proj x, Good x ∧ Beneath x ∧ Expect x hx := by
  obtain ⟨x,hx,hg,hb,hs⟩ := h
  exact ⟨x,hx,hg,hb,g x hx hs⟩

theorem exists_expected_below (R : A →L[ℂ] B) (hR : Retraction M P j R)
    (z : B) (hz : IsStarProjection z) (hz0 : z ≠ 0) :
    ∃ (p : B) (hp : IsStarProjection p), p ≠ 0 ∧ z * p = p ∧
      ∃ E, IsExpectation (inducedCorner M P j p hp) E ∧
        NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E := by
  apply choose_extra (Proj := fun p : P.toStarSubalgebra => IsStarProjection p)
    (Good := fun p => p ≠ 0) (Beneath := fun p => z * p = p)
    (State := fun p hp => HasFaithfulNormalState (corner P p hp))
    (Expect := fun p hp => ∃ E, IsExpectation (inducedCorner M P j p hp) E ∧
      NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E)
    (exists_sigmaFinite_below P z hz hz0)
  intro p hp hφ
  exact (exists_restricted M P j R hR p hp).elim
    (fun T hT => exists_expected_of_faithful (corner M (j p) (hp.map j)) (corner P p hp)
      (inducedCorner M P j p hp) hφ T hT)

end ExpectationGap.FaithfulRetractionLocalization

#print axioms ExpectationGap.FaithfulRetractionLocalization.exists_expected_below
