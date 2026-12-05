import FaithfulRetractionExpectation
import ProperlyInfiniteBimoduleRetraction
import ExpectationGapAssembly
/-! In a properly infinite range carrying a faithful normal state,
each strict tester defect separately suffices for a normal expectation. -/
noncomputable section
namespace ExpectationGap.ProperlyInfiniteFaithfulExpectation
open scoped ComplexOrder Topology
open Candidate2ConcreteNormalJordan DistinctEntryNormality
open Candidate2FiniteBranch ConcreteVectorState ProperlyInfiniteBimoduleRetraction
  TwoSidedUniversalAverage Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 800000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H) (hMN : M ≤ N)
local notation "i" => TwoSidedUniversalNormality.canonicalInclusion M N hMN
local notation "B" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
theorem exists_of_retraction (φ : M.toStarSubalgebra →P[ℂ] ℂ) (hnφ : Candidate2ConcreteNormalJordan.IsUltraweak M φ)
    (hfφ : ∀ x : M.toStarSubalgebra, 0 ≤ x → φ x = 0 → x = 0) (hne : φ 1 ≠ 0)
    (h : HasNormalHermitianRetraction M N hMN) :
    ∃ E : A →L[ℂ] B, IsExpectation i E ∧ IsUltraweaklyContinuous M N E := by
  obtain ⟨R,hn,hs,hfix,hL,hR⟩ := h
  exact FaithfulRetractionExpectation.exists_normal_expectation M N φ hnφ hfφ hne i R hn hs hL hR
    ((congrArg R (map_one i)).symm.trans (hfix 1))

theorem exists_of_symDefect (φ : M.toStarSubalgebra →P[ℂ] ℂ) (hnφ : Candidate2ConcreteNormalJordan.IsUltraweak M φ)
    (hfφ : ∀ x : M.toStarSubalgebra, 0 ≤ x → φ x = 0 → x = 0) (hne : φ 1 ≠ 0)
    (T : A →L[ℂ] B) (hT : boundedUnital T)
    (hN : IsUltraweaklyContinuous M N T) (hd : symDefect i T < 2)
    (u v : B) (hu : star u*u=1) (hv : star v*v=1) (hvu : star v*u=0) :
    ∃ E : A →L[ℂ] B, IsExpectation i E ∧ IsUltraweaklyContinuous M N E :=
  exists_of_retraction M N hMN φ hnφ hfφ hne (retraction_of_symDefect_lt_two M N hMN T hT hN hd u v hu hv hvu)

theorem exists_of_opDefect (φ : M.toStarSubalgebra →P[ℂ] ℂ) (hnφ : Candidate2ConcreteNormalJordan.IsUltraweak M φ)
    (hfφ : ∀ x : M.toStarSubalgebra, 0 ≤ x → φ x = 0 → x = 0) (hne : φ 1 ≠ 0)
    (T : A →L[ℂ] B) (hT : boundedUnital T)
    (hN : IsUltraweaklyContinuous M N T)
    (hd : opDefect i (StarSubalgebra.inclusion_injective (fun _ hx => hMN hx)) T < 2)
    (u v : B) (hu : star u*u=1) (hv : star v*v=1) (hvu : star v*u=0) :
    ∃ E : A →L[ℂ] B, IsExpectation i E ∧ IsUltraweaklyContinuous M N E :=
  exists_of_retraction M N hMN φ hnφ hfφ hne (retraction_of_opDefect_lt_two M N hMN T hT hN hd u v hu hv hvu)

end ExpectationGap.ProperlyInfiniteFaithfulExpectation
#print axioms ExpectationGap.ProperlyInfiniteFaithfulExpectation.exists_of_symDefect
#print axioms ExpectationGap.ProperlyInfiniteFaithfulExpectation.exists_of_opDefect
