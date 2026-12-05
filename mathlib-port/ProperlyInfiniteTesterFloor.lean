import ProperlyInfiniteMatrixCorner
import EffectFloorOnInclusion
import TwoSidedUniversalNormality
/-! Scalar floor to a normal Hermitian completely bounded tester, with
no loss in either defect or the operator norm cap. -/
open ContinuousLinearMap
open scoped Topology ComplexOrder
namespace ExpectationGap.ProperlyInfiniteTesterFloor
open ProperlyInfiniteFloorExtraction Candidate2Hermitian DistinctEntryNormality
  ColumnOrbit PointwiseWOT TwoSidedFloor Statement
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 900000
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H

private theorem ambient_scalar_floor (hMN : P ≤ A) (T : A →L[ℂ] P) (δ : ℝ)
    (hf : ∀ y : P, 0 ≤ y → y ≤ 1 → y - algebraMap ℝ P δ ≤ T ((StarSubalgebra.inclusion hMN) y)) :
    ∀ y : P, 0 ≤ (y : Op) → (y : Op) ≤ 1 → (y : Op) - (δ:ℂ) • 1 ≤ (T ((StarSubalgebra.inclusion hMN) y) : Op) := by
  intro y h0 h1
  have h := hf y h0 h1
  change (y : Op) - ((algebraMap ℝ P δ : P) : Op) ≤ (T ((StarSubalgebra.inclusion hMN) y) : Op) at h
  rw [Algebra.algebraMap_eq_smul_one] at h
  rw [Complex.coe_smul]
  exact h

theorem exists_tester_of_scalar_floor (hMN : P ≤ A)
    (T : A →L[ℂ] P) (hN : IsUltraweaklyContinuous M N T) (δ : ℝ)
    (hf : ∀ y : P, 0 ≤ y → y ≤ 1 → y - algebraMap ℝ P δ ≤ hermitianPart T ((StarSubalgebra.inclusion hMN) y))
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    ∃ E : A →L[ℂ] P, IsUltraweaklyContinuous M N E ∧ (∀ x, E (star x) = star (E x)) ∧
      RectangularBound (N := N) ‖T‖ (ofBoundedLinearMap M E) ∧
      MatrixFloor (StarSubalgebra.inclusion hMN) M.toStarSubalgebra.subtype E δ := by
  have hc := ProperlyInfiniteMatrixCorner.hasPhaseCorners_of_effect_floor M N hMN (hermitianPart T) δ
    (ambient_scalar_floor M N hMN _ δ hf)
  obtain ⟨E, hEN, hES, hEC, hEF⟩ := exists_normal_hermitian_cb_floor_of_phase_corners
    M N hMN (hermitianPart T) δ (UltraweakOperations.continuous_ultraweak_hermitianPart N M T hN)
    (hermitianPart_map_star T) u v hu hv hvu hc
  refine ⟨E, hEN, hES, ?_, hEF⟩
  intro m n X; exact (hEC m n X).trans (mul_le_mul_of_nonneg_right (norm_hermitianPart_le T) (ContinuousLinearMap.opNorm_nonneg _))

/-- A normal Hermitian bimodule map with controlled norm at all matrix
levels and the original defect floor. It need not yet be positive. -/
def BimoduleOutput (hMN : M ≤ N) (C δ : ℝ) : Prop :=
  ∃ E : A →L[ℂ] P, IsUltraweaklyContinuous M N E ∧
    TwoSidedUniversalAverage.LeftModuleMap (StarSubalgebra.inclusion (fun _ hx => hMN hx)) E ∧
    TwoSidedUniversalAverage.RightModuleMap (StarSubalgebra.inclusion (fun _ hx => hMN hx)) E ∧
    (∀ x, E (star x) = star (E x)) ∧ RectangularBound (N := N) C (ofBoundedLinearMap M E) ∧
    MatrixFloor (StarSubalgebra.inclusion (fun _ hx => hMN hx)) M.toStarSubalgebra.subtype E δ

variable (hMN : M ≤ N)
local notation "Incl" => TwoSidedUniversalNormality.canonicalInclusion M N hMN

theorem bimoduleOutput_of_tester
    (T : A →L[ℂ] P) (δ : ℝ)
    (ht : ∃ E : A →L[ℂ] P, IsUltraweaklyContinuous M N E ∧ (∀ x, E (star x) = star (E x)) ∧
      RectangularBound (N := N) ‖T‖ (ofBoundedLinearMap M E) ∧
      MatrixFloor Incl M.toStarSubalgebra.subtype E δ) :
    BimoduleOutput M N hMN ‖T‖ δ := by
  obtain ⟨E, hE, hs, hc, hf⟩ := ht
  obtain ⟨R, hL, hR, hS, hC, hF, hNor⟩ :=
    TwoSidedUniversalNormality.exists_ultraweak_hermitian_bimodule_with_spatial_floor
      M N hMN E (norm_nonneg T) hc hE hs hf
  exact ⟨R, hNor, hL, hR, hS, hC, hF⟩

/-- Full operator-norm defect: the original unital tester is merely
bounded normal. The new normal Hermitian bimodule map has the exact same
half-defect floor and all its matrix norms are bounded by the old norm. -/
theorem bimoduleOutput_of_opDefect (T : A →L[ℂ] P)
    (hT : boundedUnital T) (hN : IsUltraweaklyContinuous M N T)
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    BimoduleOutput M N hMN ‖T‖
      (opDefect Incl (StarSubalgebra.inclusion_injective (fun _ hx => hMN hx)) T / 2) := by
  let hj : Function.Injective Incl := StarSubalgebra.inclusion_injective _
  apply bimoduleOutput_of_tester M N hMN T
  exact exists_tester_of_scalar_floor M N (fun _ hx => hMN hx) T hN _
    (inclusion_effect_floor Incl hj T hT) u v hu hv hvu

/-- A tester controlled only on selfadjoint unitaries also furnishes the
same full matrix effect floor. No CB, positivity, or bimodularity is
required of the original tester. -/
theorem bimoduleOutput_of_symDefect (T : A →L[ℂ] P)
    (hT : boundedUnital T) (hN : IsUltraweaklyContinuous M N T)
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    BimoduleOutput M N hMN ‖T‖ (symDefect Incl T / 2) := by
  let hj : Function.Injective Incl := StarSubalgebra.inclusion_injective _
  apply bimoduleOutput_of_tester M N hMN T
  exact exists_tester_of_scalar_floor M N (fun _ hx => hMN hx) T hN _
    (Candidate2Spectral.concrete_effect_floor_of_symDefect M Incl hj T hT) u v hu hv hvu

end
end ExpectationGap.ProperlyInfiniteTesterFloor
