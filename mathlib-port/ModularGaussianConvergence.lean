import ModularGraphCoreSmoothing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence in modular scalar spectral measures

These integrals are the squared norms of the two spectral error terms:
the first for an arbitrary vector, the second for a vector in the
domain of the unbounded coordinate multiplier. The second estimate
does not assume a bounded operator or a bounded spectral coordinate.
-/
open Filter Set MeasureTheory
open scoped Topology
namespace ExpectationGap.ModularGaussianConvergence
open ModularGraphCoreSmoothing
noncomputable section

theorem gaussian_error_integral_tendsto (μ : Measure ℝ)
    (hpos : ∀ᵐ r ∂μ, 0 < r) {w : ℝ → ℝ} (hw : Integrable w μ)
    (hw0 : ∀ᵐ r ∂μ, 0 ≤ w r) :
    Tendsto (fun t => ∫ r, (gaussianCutoff t r - 1)^2 * w r ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hm (t : ℝ) : AEStronglyMeasurable
      (fun r => (gaussianCutoff t r - 1)^2 * w r) μ :=
    (((gaussianCutoff_measurable t).sub measurable_const).pow_const 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ r ∂μ,
      ‖(gaussianCutoff t r - 1)^2 * w r‖ ≤ w r := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hw0] with r hr
    have ht' : 0 ≤ t := le_of_lt ht
    have h₁ := gaussianCutoff_le_one ht' r
    have h₀ := gaussianCutoff_nonneg t r
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hr)]
    exact mul_le_of_le_one_left hr (by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)])
  have hl : ∀ᵐ r ∂μ, Tendsto (fun t => (gaussianCutoff t r - 1)^2 * w r)
      (𝓝[>] 0) (𝓝 ((fun _ : ℝ => (0 : ℝ)) r)) := by
    filter_upwards [hpos] with r hr
    have hg : Tendsto (fun t => gaussianCutoff t r) (𝓝[>] 0) (𝓝 1) := (gaussianCutoff_tendsto_one hr).mono_left nhdsWithin_le_nhds
    simpa using (((hg.sub_const 1).pow 2).mul_const (w r))
  simpa using tendsto_integral_filter_of_dominated_convergence w
    (Eventually.of_forall hm) hb hw hl

theorem gaussian_source_error_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ r ∂μ, 0 < r) :
    Tendsto (fun t => ∫ r, (gaussianCutoff t r - 1)^2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  simpa using gaussian_error_integral_tendsto μ hpos (integrable_const (1 : ℝ))
    (Eventually.of_forall (fun _ => zero_le_one))

theorem gaussian_domain_error_tendsto (μ : Measure ℝ) (hpos : ∀ᵐ r ∂μ, 0 < r)
    (hdom : Integrable (fun r : ℝ => r^2) μ) :
    Tendsto (fun t => ∫ r, (r * gaussianCutoff t r - r)^2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have he (t r : ℝ) : (r * gaussianCutoff t r - r)^2 = (gaussianCutoff t r - 1)^2 * r^2 := by ring
  simpa only [he] using gaussian_error_integral_tendsto μ hpos hdom
    (Eventually.of_forall (fun r => sq_nonneg r))

end
end ExpectationGap.ModularGaussianConvergence
