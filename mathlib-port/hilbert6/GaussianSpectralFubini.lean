import WeakOperatorSmearing
import Hilbert6.Spectral.OperatorIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini comparison of a vectorwise time integral with a bounded PVM integral. -/
open Hilbert6.Spectral MeasureTheory Filter Set
open scoped InnerProductSpace
namespace ExpectationGap.GaussianSpectralFubini
open WeakOperatorSmearing
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem smear_eq_spectral_integral (μ : ProjectionValuedMeasure ℝ H)
    (k : ℝ → ℂ) (hk : Integrable k) (hkm : Measurable k)
    (e : ℝ → ℝ → ℂ) (hem : Measurable (Function.uncurry e))
    (he1 : ∀ s r, ‖e s r‖ ≤ 1)
    (hB : ∀ s, e s ∈ BddMeasurable ℝ)
    (U : ℝ → H →L[ℂ] H) (hU : ∀ s, U s = μ.integral (e s))
    (hm : ∀ x, AEStronglyMeasurable (fun s => U s x) volume)
    (hn : ∀ s, ‖U s‖ ≤ 1) (g : ℝ → ℂ) (hg : g ∈ BddMeasurable ℝ)
    (hFourier : ∀ x : H, ∀ᵐ r ∂(μ.assoc x), (∫ s : ℝ, k s * e s r) = g r) :
    smear k hk U hm hn = μ.integral g := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  have hprod : Integrable (Function.uncurry (fun s r => k s * e s r))
      (volume.prod (μ.assoc x)) := by
    apply (hk.norm.mul_prod (integrable_const (1 : ℝ))).mono'
    · exact ((hkm.comp measurable_fst).mul hem).aestronglyMeasurable
    · apply Eventually.of_forall
      rintro ⟨s,r⟩
      change ‖k s * e s r‖ ≤ ‖k s‖ * 1
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he1 s r) (norm_nonneg _)
  have hz : ⟪x, smear k hk U hm hn x⟫_ℂ = ⟪x, μ.integral g x⟫_ℂ := by
    rw [smear_apply, ← integral_inner (integrable_kernel_orbit k hk U hm hn x), μ.inner_integral hg]
    calc
      _ = ∫ s : ℝ, ∫ r, k s * e s r ∂(μ.assoc x) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun s => ?_
        change ⟪x, k s • U s x⟫_ℂ = ∫ r, k s * e s r ∂(μ.assoc x)
        rw [inner_smul_right, hU, μ.inner_integral (hB s), integral_const_mul]
      _ = ∫ r, ∫ s : ℝ, k s * e s r ∂volume ∂(μ.assoc x) := integral_integral_swap hprod
      _ = _ := integral_congr_ae (hFourier x)
  change ⟪smear k hk U hm hn x, x⟫_ℂ = ⟪μ.integral g x, x⟫_ℂ
  rw [← inner_conj_symm, hz, inner_conj_symm]
end
end ExpectationGap.GaussianSpectralFubini
