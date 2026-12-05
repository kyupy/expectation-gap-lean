import ModularGaussianConvergence
import Hilbert6.Spectral.Unbounded.Composition
import Hilbert6.Spectral.Unbounded.FunctionalCalculus

/-! Gaussian regularizers for the actual unbounded spectral integral. -/
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace
open Hilbert6.Spectral Hilbert6.Spectral.Unbounded
namespace ExpectationGap.ModularGaussianPVM
open ModularGraphCoreSmoothing ModularGaussianConvergence
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cutoff (t : ℝ) (r : ℝ) : ℂ := gaussianCutoff t r
abbrev coord : ℝ → ℂ := Complex.ofReal

theorem cutoff_mem {t : ℝ} (ht : 0 ≤ t) : cutoff t ∈ BddMeasurable ℝ :=
  ⟨Complex.measurable_ofReal.comp (gaussianCutoff_measurable t), 1, fun r => by
    simpa [cutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianCutoff_nonneg t r)]
      using gaussianCutoff_le_one ht r⟩

theorem coord_mul_cutoff_mem {t : ℝ} (ht : 0 < t) : coord * cutoff t ∈ BddMeasurable ℝ :=
  ⟨Complex.measurable_ofReal.mul (cutoff_mem ht.le).1, Real.exp ((4 * t)⁻¹), fun r => by
    change ‖(r : ℂ) * (gaussianCutoff t r : ℂ)‖ ≤ _
    simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using
      spectral_mul_gaussianCutoff_le ht r⟩

theorem assoc_positive_ae (μ : ProjectionValuedMeasure ℝ H) (h : μ (Iic 0) = 0) (x : H) :
    ∀ᵐ r ∂(μ.assoc x), 0 < r := by
  change ∀ᵐ r ∂(μ.assoc x), r ∈ Ioi (0 : ℝ)
  rw [ae_iff]
  change (μ.assoc x) (Ioi (0 : ℝ))ᶜ = 0
  rw [compl_Ioi]
  rw [assoc_apply_eq_norm_sq μ x measurableSet_Iic, h]
  simp

theorem error_norm_sq (μ : ProjectionValuedMeasure ℝ H) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖μ.integral (cutoff t) x - x‖ ^ 2 =
      ∫ r, (gaussianCutoff t r - 1)^2 ∂(μ.assoc x) := by
  have h1 : (1 : ℝ → ℂ) ∈ BddMeasurable ℝ := ⟨measurable_const, 1, fun _ => by simp⟩
  have hdiff := (BddMeasurable ℝ).sub_mem (cutoff_mem ht) h1
  have he := μ.integral_add hdiff h1
  rw [sub_add_cancel, μ.integral_one] at he
  have he' := congrArg (fun T : H →L[ℂ] H => T x) he
  change μ.integral (cutoff t) x = μ.integral (cutoff t - 1) x + x at he'
  rw [he', add_sub_cancel_right, norm_sq_integral_apply μ hdiff x]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  change ‖(gaussianCutoff t r : ℂ) - 1‖ ^ 2 = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem strong_cutoff (μ : ProjectionValuedMeasure ℝ H) (h : μ (Iic 0) = 0) (x : H) :
    Tendsto (fun t => μ.integral (cutoff t) x) (𝓝[>] 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := gaussian_source_error_tendsto (μ.assoc x) (assoc_positive_ae μ h x)
  have hs : Tendsto (fun t => ‖μ.integral (cutoff t) x - x‖^2) (𝓝[>] 0) (𝓝 0) :=
    hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht
                    exact (error_norm_sq μ (le_of_lt ht) x).symm)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hs)

private theorem pmap_bdd_apply (μ : ProjectionValuedMeasure ℝ H) {f : ℝ → ℂ}
    (hf : f ∈ BddMeasurable ℝ) (x : H) (hx : x ∈ integralDomain μ f) :
    pmapIntegral μ f ⟨x, hx⟩ = μ.integral f x := by
  obtain ⟨_, he⟩ := LinearPMap.ext_iff.1 (pmapIntegral_of_bddMeasurable μ hf)
  exact he (x := x) (hf := hx) (hg := trivial)

/-- Every smoothed vector belongs to the domain, with the displayed bounded image. -/
theorem smoothed_mem_graph (μ : ProjectionValuedMeasure ℝ H) {t : ℝ} (ht : 0 < t) (x : H) :
    (μ.integral (cutoff t) x, μ.integral (coord * cutoff t) x) ∈ (pmapIntegral μ coord).graph := by
  have hg := cutoff_mem ht.le
  have hfg := coord_mul_cutoff_mem ht
  have hgx : x ∈ integralDomain μ (cutoff t) := by
    rw [integralDomain_eq_top_of_bddMeasurable μ hg]; trivial
  have hfgx : x ∈ integralDomain μ (coord * cutoff t) := by
    rw [integralDomain_eq_top_of_bddMeasurable μ hfg]; trivial
  have hy := (pmapIntegral_mem_integralDomain_iff μ Complex.measurable_ofReal hg.1 ⟨x, hgx⟩).2 hfgx
  obtain ⟨_, he⟩ := (pmapIntegral_comp μ Complex.measurable_ofReal hg.1).2 ⟨x, hgx⟩ hy
  rw [← pmap_bdd_apply μ hg x hgx, ← pmap_bdd_apply μ hfg x hfgx, he]
  exact (pmapIntegral μ coord).mem_graph ⟨pmapIntegral μ (cutoff t) ⟨x, hgx⟩, hy⟩

/-- On the original unbounded domain, the bounded image is smoothing the operator image. -/
theorem cutoff_commutes_graph (μ : ProjectionValuedMeasure ℝ H) {t : ℝ} (ht : 0 < t)
    {p : H × H} (hp : p ∈ (pmapIntegral μ coord).graph) :
    μ.integral (coord * cutoff t) p.1 = μ.integral (cutoff t) p.2 := by
  obtain ⟨v, rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hp
  obtain ⟨hv, he⟩ := integral_apply_pmapIntegral μ (cutoff_mem ht.le) Complex.measurable_ofReal v
  rw [pmap_bdd_apply μ (by rw [mul_comm]; exact coord_mul_cutoff_mem ht) _ hv] at he
  simpa only [mul_comm (cutoff t) coord] using he.symm

/-- For any dense ordinary orbit, the Gaussian image pairs form a graph core
of the actual unbounded selfadjoint operator, with no spectral convergence assumptions. -/
theorem gaussian_orbit_graphCore (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hpos : spectralMeasure hA (Iic 0) = 0) (d : Set H) (hd : Dense d) :
    (A.graph : Set (H × H)) ⊆ closure (range (fun i : {t : ℝ // 0 < t} × d =>
      ((spectralMeasure hA).integral (cutoff i.1) i.2,
       (spectralMeasure hA).integral (coord * cutoff i.1) i.2))) := by
  let μ := spectralMeasure hA
  let width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hw (n : ℕ) : 0 < width n := by dsimp [width]; positivity
  have ht : Tendsto width atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hw⟩
  apply graphCore_of_commuting_smoothing A d hd _ _ atTop
    (fun n => μ.integral (cutoff (width n))) (fun n => μ.integral (coord * cutoff (width n)))
  · intro n x hx
    exact ⟨(⟨width n, hw n⟩, ⟨x, hx⟩), rfl⟩
  · intro n p hp
    have hEq : pmapIntegral μ coord = A := pmapIntegral_spectralMeasure hA
    exact cutoff_commutes_graph μ (hw n) (hEq.symm ▸ hp)
  · intro x
    exact (strong_cutoff μ hpos x).comp ht

end
end ExpectationGap.ModularGaussianPVM
