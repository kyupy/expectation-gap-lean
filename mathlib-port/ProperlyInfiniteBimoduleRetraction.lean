import ProperlyInfiniteTesterFloor
import SignedBimoduleCentralCap

/-! A normal unital tester with defect strictly below two on a properly
infinite range yields an actual ultraweakly continuous Hermitian bimodule
retraction. Positivity of the retraction is not asserted. -/
open ContinuousLinearMap
open scoped Topology ComplexOrder
namespace ExpectationGap.ProperlyInfiniteBimoduleRetraction
open ProperlyInfiniteTesterFloor Candidate2Hermitian DistinctEntryNormality
  SignedBimoduleCentralCap Candidate2Normalize TwoSidedUniversalAverage Statement
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
variable (hMN : M ≤ N)
local notation "Incl" => TwoSidedUniversalNormality.canonicalInclusion M N hMN

/-- A retraction with the explicitly verified properties. No positive or
normal conditional expectation is built into this predicate. -/
def HasNormalHermitianRetraction : Prop :=
  ∃ B : A →L[ℂ] P, IsUltraweaklyContinuous M N B ∧ (∀ x, B (star x) = star (B x)) ∧
    (∀ p, B (Incl p) = p) ∧ LeftModuleMap Incl B ∧ RightModuleMap Incl B

/-- Inverting the central unit value uses only the 1-by-1 instance of the
quantitative floor. The inverse is positive and commutes with every value,
so the normalized map stays Hermitian even though B need not be positive. -/
theorem retraction_of_bimoduleOutput {C δ : ℝ}
    (hδ : δ < 1) (h : BimoduleOutput M N hMN C δ) :
    HasNormalHermitianRetraction M N hMN := by
  obtain ⟨B, hN, hL, hR, hS, _, hF⟩ := h
  have hf := unitFloor_of_matrixFloor M N Incl B hS hF
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  have hu := isUnit_of_positive_floor hpos hf
  let a := hu.unit
  have ha : (a : P) = B 1 := hu.unit_spec
  have h0 : 0 ≤ B 1 := (algebraMap_nonneg P hpos.le).trans hf
  have hInv := IsSelfAdjoint.of_nonneg (inv_unitValue_nonneg B h0 a ha)
  obtain ⟨hfix,hleft,hright⟩ := normalized_bimodule_retraction Incl B hL (fun p x => hR x p) a ha
  refine ⟨normalizeWithUnit a B, continuous_ultraweak_normalizeWithUnit N M B a hN,
    ?_, hfix, hleft, fun x p => hright p x⟩
  intro x
  simp only [normalizeWithUnit_apply, hS, star_mul, hInv.star_eq]
  exact (inv_unitValue_commute Incl B hL (fun p x => hR x p) a ha (star (B x))).eq

theorem retraction_of_symDefect_lt_two (T : A →L[ℂ] P)
    (hT : boundedUnital T) (hN : IsUltraweaklyContinuous M N T) (hd : symDefect Incl T < 2)
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    HasNormalHermitianRetraction M N hMN :=
  retraction_of_bimoduleOutput M N hMN (by linarith : symDefect Incl T / 2 < 1)
    (bimoduleOutput_of_symDefect M N hMN T hT hN u v hu hv hvu)

theorem retraction_of_opDefect_lt_two (T : A →L[ℂ] P)
    (hT : boundedUnital T) (hN : IsUltraweaklyContinuous M N T)
    (hd : opDefect Incl (StarSubalgebra.inclusion_injective (fun _ hx => hMN hx)) T < 2)
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    HasNormalHermitianRetraction M N hMN :=
  retraction_of_bimoduleOutput M N hMN (by linarith :
    opDefect Incl (StarSubalgebra.inclusion_injective (fun _ hx => hMN hx)) T / 2 < 1)
    (bimoduleOutput_of_opDefect M N hMN T hT hN u v hu hv hvu)

end
end ExpectationGap.ProperlyInfiniteBimoduleRetraction
