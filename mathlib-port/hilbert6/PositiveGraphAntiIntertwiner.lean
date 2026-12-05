import ModularGaussianPVM
import Hilbert6.Operators.Modular.Intertwining

/-! Vanishing of anti-intertwiners from a strictly positive spectral measure
to a positive unbounded operator. Only the real Cayley contraction of the
source is used, with no resolvent assumptions on either operator. -/
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace
open Hilbert6.Spectral Hilbert6.Spectral.Unbounded
namespace ExpectationGap.PositiveGraphAntiIntertwiner
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def weight (r : ℝ) : ℝ := (1+|r|)⁻¹
private def a (r : ℝ) : ℂ := weight r
private def b : ℝ → ℂ := 1-a
private def c : ℝ → ℂ := a-b
private def d (r : ℝ) : ℂ := (|r| : ℝ)

private theorem hw (r : ℝ) : 0 < weight r ∧ weight r ≤ 1 := by
  unfold weight
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg r])
private theorem ha : a ∈ BddMeasurable ℝ := by
  refine ⟨by unfold a weight; fun_prop, 1, fun r => ?_⟩
  simpa [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw r).1] using (hw r).2
private theorem hb : b ∈ BddMeasurable ℝ :=
  (BddMeasurable ℝ).sub_mem ⟨measurable_const,1,fun _ => by simp⟩ ha
private theorem hc : c ∈ BddMeasurable ℝ := (BddMeasurable ℝ).sub_mem ha hb
private theorem hc_norm (r : ℝ) : ‖c r‖ = |2 * weight r - 1| := by
  have e : c r = ((2 * weight r - 1 : ℝ) : ℂ) := by
    change (weight r : ℂ) - (1 - (weight r : ℂ)) = _
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
private theorem hc_le (r : ℝ) : ‖c r‖ ≤ 1 := by
  rw [hc_norm, abs_le]
  constructor <;> linarith [(hw r).1,(hw r).2]
private theorem hc_lt {r : ℝ} (hr : 0 < r) : ‖c r‖ < 1 := by
  have hh : weight r < 1 := by
    rw [weight, inv_lt_one₀ (by positivity), abs_of_pos hr]
    linarith
  rw [hc_norm, abs_lt]
  constructor <;> linarith [(hw r).1]
private theorem hcn (n : ℕ) : c^n ∈ BddMeasurable ℝ := by
  refine ⟨hc.1.pow_const n,1,fun r => ?_⟩
  change ‖c r^n‖ ≤ 1
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hc_le r)
private theorem hda : d * a = b := by
  funext r
  change ((|r| : ℝ) : ℂ) * (((1+|r|)⁻¹ : ℝ) : ℂ) = 1 - (((1+|r|)⁻¹ : ℝ) : ℂ)
  exact_mod_cast (show |r| * (1+|r|)⁻¹ = 1 - (1+|r|)⁻¹ by
    field_simp [show (1+|r|) ≠ 0 by positivity]; ring)

private theorem pmap_bdd (μ : ProjectionValuedMeasure ℝ E) {f : ℝ → ℂ}
    (hf : f ∈ BddMeasurable ℝ) (x : E) (hx : x ∈ integralDomain μ f) :
    pmapIntegral μ f ⟨x,hx⟩ = μ.integral f x :=
  (LinearPMap.ext_iff.1 (pmapIntegral_of_bddMeasurable μ hf)).2 (x := x) (hf := hx) (hg := trivial)

private theorem cut_graph (μ : ProjectionValuedMeasure ℝ E) (x : E) :
    (μ.integral a x, μ.integral b x) ∈ (pmapIntegral μ d).graph := by
  have hd : Measurable d := by unfold d; fun_prop
  have hfg : d*a ∈ BddMeasurable ℝ := hda ▸ hb
  have hx : x ∈ integralDomain μ a := by rw [integralDomain_eq_top_of_bddMeasurable μ ha]; trivial
  have hx' : x ∈ integralDomain μ (d*a) := by rw [integralDomain_eq_top_of_bddMeasurable μ hfg]; trivial
  have hy := (pmapIntegral_mem_integralDomain_iff μ hd ha.1 ⟨x,hx⟩).2 hx'
  obtain ⟨_,he⟩ := (pmapIntegral_comp μ hd ha.1).2 ⟨x,hx⟩ hy
  rw [← hda, ← pmap_bdd μ ha x hx, ← pmap_bdd μ hfg x hx', he]
  exact (pmapIntegral μ d).mem_graph ⟨_,hy⟩

private theorem strong_cayley (μ : ProjectionValuedMeasure ℝ E) (hpos : μ (Iic 0) = 0) (x : E) :
    Tendsto (fun n : ℕ => μ.integral (c^n) x) atTop (𝓝 0) := by
  have hs (n : ℕ) : AEStronglyMeasurable (fun r => ‖c r ^ n‖^2) (μ.assoc x) :=
    (((hc.1.pow_const n).norm).pow_const 2).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ r ∂μ.assoc x, ‖‖c r ^ n‖^2‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_pow]
    exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hc_le r))
  have hlim : ∀ᵐ r ∂μ.assoc x, Tendsto (fun n : ℕ => ‖c r ^ n‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ModularGaussianPVM.assoc_positive_ae μ hpos x] with r hr
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hc_lt hr)).norm.pow 2)
  have hsq : Tendsto (fun n : ℕ => ‖μ.integral (c^n) x‖^2) atTop (𝓝 0) := by
    simpa only [norm_sq_integral_apply μ (hcn _) x, Pi.pow_apply, integral_zero] using
      (tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ)) hs
        (integrable_const (1:ℝ)) hbound hlim)
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq)

omit [CompleteSpace F] in
theorem anti_intertwiner_zero (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (hpos : spectralMeasure hS (Iic 0) = 0) (T : F →ₗ.[ℂ] F) (hT : IsPositive T)
    (L : E →L[ℂ] F) (hL : ∀ p ∈ S.graph, (L p.1, -(L p.2)) ∈ T.graph) : L = 0 := by
  let μ := spectralMeasure hS
  have hD : pmapIntegral μ d = S :=
    (pmapIntegral_congr_of_null μ (by unfold d; fun_prop) Complex.measurable_ofReal
      measurableSet_Iic hpos (fun r hr => by
        have hh : 0 < r := lt_of_not_ge hr
        simp [d, abs_of_pos hh])).trans (pmapIntegral_spectralMeasure hS)
  have hab : a+b=1 := by unfold b; abel
  have hac : c+b=a := sub_add_cancel a b
  have hadd := μ.integral_add ha hb
  rw [hab, μ.integral_one] at hadd
  have hsub := μ.integral_add hc hb
  rw [hac] at hsub
  have hineq (x : E) : ‖L x‖ ≤ ‖L (μ.integral c x)‖ := by
    let y := μ.integral a x
    let z := μ.integral b x
    have h₁ : x = y + z := DFunLike.congr_fun hadd x
    have h₂ : μ.integral c x = y-z := eq_sub_of_add_eq (DFunLike.congr_fun hsub.symm x)
    have hp := cut_graph μ x
    rw [hD] at hp
    have hgraph := hL _ hp
    obtain ⟨w,hw₁,hw₂⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
    have hk := hT.2 w
    change (w:F) = L y at hw₁
    change T w = -(L z) at hw₂
    rw [hw₁, hw₂, inner_neg_right, Complex.neg_re] at hk
    have hnorm : ‖L y + L z‖^2 ≤ ‖L y-L z‖^2 := by
      rw [@norm_add_sq ℂ, @norm_sub_sq ℂ]
      change _ + 2 * (⟪L y, L z⟫_ℂ).re + _ ≤ _ - 2 * (⟪L y, L z⟫_ℂ).re + _
      linarith
    calc
      ‖L x‖ = ‖L y + L z‖ := congrArg norm ((congrArg L h₁).trans (map_add L y z))
      _ ≤ ‖L y - L z‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm
      _ = _ := by rw [h₂, map_sub]
  ext x
  have hm (n : ℕ) : ‖L x‖ ≤ ‖L (μ.integral (c^n) x)‖ := by
    induction n with
    | zero => simp [μ.integral_one]
    | succ n ih =>
      apply ih.trans
      have e := μ.integral_mul hc (hcn n)
      rw [pow_succ', e]; exact hineq (μ.integral (c^n) x)
  have hzero := (L.continuous.tendsto 0).comp (strong_cayley μ hpos x)
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds hzero.norm hm
  simpa using hh
end
end ExpectationGap.PositiveGraphAntiIntertwiner
#print axioms ExpectationGap.PositiveGraphAntiIntertwiner.anti_intertwiner_zero
