import ProperlyInfiniteBimoduleRetraction
import FaithfulRetractionLocalization

/-! Either strict defect bound produces a normally expected nonzero
subprojection below every nonzero range projection. The range itself
need not carry a faithful normal state. No global gluing is used here. -/
noncomputable section
open scoped Topology
namespace ExpectationGap.ProperlyInfiniteLocalExpectation

open Candidate2AlgebraCorner Candidate2FiniteBranch CarrierAmplification
  ConcreteVectorState ProperlyInfiniteBimoduleRetraction DistinctEntryNormality Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H) (hMN : M ≤ N)
local notation "i" => TwoSidedUniversalNormality.canonicalInclusion M N hMN
local notation "B" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra

/-- The conclusion says the inclusion on an actual projection corner is normally expected. -/
def ExpectedBelow (z : B) : Prop :=
  ∃ (p : B) (hp : IsStarProjection p), p ≠ 0 ∧ z * p = p ∧
    ∃ E, IsExpectation (inducedCorner N M i p hp) E ∧
      NormalMap (corner N (i p) (hp.map i)) (corner M p hp) E

theorem below_of_retraction (h : HasNormalHermitianRetraction M N hMN)
    (z : B) (hz : IsStarProjection z) (hz0 : z ≠ 0) : ExpectedBelow M N hMN z := by
  obtain ⟨R,hn,hs,hfix,hL,hR⟩ := h
  exact FaithfulRetractionLocalization.exists_expected_below N M i R ⟨hn,hs,hfix,hL,hR⟩ z hz hz0

theorem below_of_symDefect (T : A →L[ℂ] B) (hT : boundedUnital T)
    (hN : IsUltraweaklyContinuous M N T) (hd : symDefect i T < 2)
    (u v : B) (hu : star u*u=1) (hv : star v*v=1) (hvu : star v*u=0)
    (z : B) (hz : IsStarProjection z) (hz0 : z ≠ 0) : ExpectedBelow M N hMN z :=
  below_of_retraction M N hMN (retraction_of_symDefect_lt_two M N hMN T hT hN hd u v hu hv hvu) z hz hz0

theorem below_of_opDefect (T : A →L[ℂ] B) (hT : boundedUnital T)
    (hN : IsUltraweaklyContinuous M N T)
    (hd : opDefect i (StarSubalgebra.inclusion_injective (fun _ hx => hMN hx)) T < 2)
    (u v : B) (hu : star u*u=1) (hv : star v*v=1) (hvu : star v*u=0)
    (z : B) (hz : IsStarProjection z) (hz0 : z ≠ 0) : ExpectedBelow M N hMN z :=
  below_of_retraction M N hMN (retraction_of_opDefect_lt_two M N hMN T hT hN hd u v hu hv hvu) z hz hz0

end ExpectationGap.ProperlyInfiniteLocalExpectation
#print axioms ExpectationGap.ProperlyInfiniteLocalExpectation.below_of_symDefect
#print axioms ExpectationGap.ProperlyInfiniteLocalExpectation.below_of_opDefect
