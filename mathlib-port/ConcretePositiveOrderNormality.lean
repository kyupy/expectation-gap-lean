import ConcreteFiniteVectorSupport
import ConcretePredualApproximation
import ConcretePredualRepresentation
import PositiveFaithfulTail
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Tactic.FieldSimp

/-!
# The positive order-normality criterion in the concrete ultraweak topology

Finite commutant-orbit supports allow one to obtain a faithful finite-vector
test locally, without separability or sigma-finiteness. Faithful tail
saturation gives the quantitative positivity step. The ensuing finite-vector
mixed bounds are converted to the norm closure of vector coefficients and
then to a single exact square-summable coefficient pair.
-/

noncomputable section
open Filter Set
open scoped InnerProductSpace ComplexOrder Topology

namespace ExpectationGap.ConcretePositiveOrderNormality

open ConcreteVectorState ConcreteFiniteVectorSupport ConcretePredualDuality
  ConcretePredualApproximation ConcretePredualRepresentation PositiveFaithfulTail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

private def realPart {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A]
    [IsScalarTower ℝ ℂ A] (f : A →L[ℂ] ℂ) : A →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (f.toLinearMap.restrictScalars ℝ)

private def vectorMassLinear (M : VonNeumannAlgebra H) (F : Finset H) :
    M.toStarSubalgebra →ₗ[ℝ] ℝ :=
  ∑ ξ ∈ F, realPart (vectorFunctional M ξ)

private theorem vectorMassLinear_apply (M : VonNeumannAlgebra H) (F : Finset H)
    (T : M.toStarSubalgebra) : vectorMassLinear M F T = vectorMass M F T := by
  unfold vectorMassLinear vectorMass
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun ξ _ => inner_re_symm (𝕜 := ℂ) ξ (T.val ξ))

private theorem support_starProjection (M : VonNeumannAlgebra H) (F : Finset H) :
    IsStarProjection (support M F) :=
  ⟨Subtype.ext (support_isProjection M F).isIdempotentElem.eq,
    Subtype.ext (support_isProjection M F).isSelfAdjoint.star_eq⟩

private theorem norm_map_eq_re (M : VonNeumannAlgebra H)
    (φ : M.toStarSubalgebra →P[ℂ] ℂ) {T : M.toStarSubalgebra} (hT : 0 ≤ T) :
    ‖φ T‖ = (φ T).re := by
  simpa only [Complex.ofReal_re] using
    congrArg Complex.re (Complex.norm_of_nonneg' (φ.map_nonneg hT))

private theorem exists_corner_threshold (M : VonNeumannAlgebra H)
    (φ : M.toStarSubalgebra →P[ℂ] ℂ) (F : Finset H)
    (hdec : ∀ a : ℕ → M.toStarSubalgebra, Antitone a → (∀ n, a n ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun n => φ (a n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T ∈ Icc 0 (support M F), vectorMass M F T < δ → ‖φ T‖ < ε := by
  let ω := vectorMassLinear M F
  let f := realPart (φ : M.toStarSubalgebra →L[ℂ] ℂ)
  have hωmono : Monotone ω := by
    intro a b hab
    have hlo : 0 ≤ ω (b - a) := by
      rw [show ω (b - a) = vectorMass M F (b - a) from vectorMassLinear_apply _ _ _]
      exact vectorMass_nonneg M F (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at hlo
  have hfmono : Monotone f := fun _ _ h => (Complex.le_def.mp (φ.monotone h)).1
  have hωcont : Continuous (fun T : WOTCarrier M => ω (wotToNorm M T)) := by
    simpa only [ω, vectorMassLinear_apply] using continuous_vectorMass_wot M F
  have hfaith : ∀ T ∈ Icc 0 (support M F), ω T = 0 → T = 0 :=
    fun T hT hm => eq_zero_of_vectorMass_eq_zero M F hT.1 hT.2
      ((vectorMassLinear_apply M F T).symm.trans hm)
  have hrealdec : ∀ a : ℕ → M.toStarSubalgebra, Antitone a → (∀ n, a n ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun n => f (a n)) atTop (𝓝 0) := by
    intro a hanti hbound hlb
    change Tendsto (fun n => (φ (a n)).re) atTop (𝓝 0)
    exact (Complex.continuous_re.tendsto 0).comp (hdec a hanti hbound hlb)
  obtain ⟨δ, hδ, hthreshold⟩ := exists_mass_threshold_of_orderDecay M (support M F)
    (support_starProjection M F) ω f hωmono hfmono hωcont hfaith hrealdec hε
  refine ⟨δ, hδ, fun T hT ht => ?_⟩
  rw [norm_map_eq_re M φ hT.1]
  exact hthreshold T hT ((vectorMassLinear_apply M F T).trans_lt ht)

private theorem vectorMass_star_mul_self (M : VonNeumannAlgebra H) (F : Finset H)
    (b : M.toStarSubalgebra) : vectorMass M F (star b * b) = ∑ ξ ∈ F, ‖b.val ξ‖ ^ 2 := by
  unfold vectorMass
  refine Finset.sum_congr rfl fun ξ _ => ?_
  change (⟪(star b.val * b.val) ξ, ξ⟫_ℂ).re = _
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, b.val.adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (b.val ξ)

private theorem norm_compress_le (M : VonNeumannAlgebra H) (F : Finset H)
    (T : M.toStarSubalgebra) : ‖support M F * T * support M F‖ ≤ ‖T‖ := by
  have he := (support_starProjection M F).norm_le
  calc
    _ ≤ ‖support M F * T‖ * ‖support M F‖ := norm_mul_le _ _
    _ ≤ ‖support M F * T‖ := mul_le_of_le_one_right (norm_nonneg _) he
    _ ≤ ‖support M F‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) he

private theorem norm_compress_apply_le (M : VonNeumannAlgebra H) {F : Finset H}
    (T : M.toStarSubalgebra) {ξ : H} (hξ : ξ ∈ F) :
    ‖(support M F * T * support M F).val ξ‖ ≤ ‖T.val ξ‖ := by
  change ‖(support M F).val (T.val ((support M F).val ξ))‖ ≤ _
  rw [support_apply_of_mem M hξ]
  exact ((support M F).val.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (support_isProjection M F).norm_le)

set_option maxHeartbeats 750000 in
/-- A faithful corner threshold implies a finite-vector mixed bound for the
compressed scalar functional. The norm coefficient can be made arbitrarily small. -/
theorem exists_corner_mixed_bound (M : VonNeumannAlgebra H)
    (φ : M.toStarSubalgebra →P[ℂ] ℂ) (F : Finset H)
    (hac : ∀ ε > 0, ∃ δ > 0, ∀ T ∈ Icc 0 (support M F),
      vectorMass M F T < δ → ‖φ T‖ < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ κ ≥ 0, ∀ T : M.toStarSubalgebra,
      ‖φ (support M F * T * support M F)‖ ≤
        η * ‖T‖ + κ * ∑ ξ ∈ F, ‖T.val ξ‖ := by
  let e := support M F
  let f : M.toStarSubalgebra →L[ℂ] ℂ := φ
  let c := η / (‖f‖ + 1)
  have hc : 0 < c := div_pos hη (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  obtain ⟨δ, hδ, hthreshold⟩ := hac (c ^ 2) (pow_pos hc 2)
  let d := Real.sqrt δ
  have hd : 0 < d := Real.sqrt_pos.2 hδ
  let κ := ‖f‖ / d
  have hκ : 0 ≤ κ := div_nonneg (norm_nonneg _) hd.le
  refine ⟨κ, hκ, fun T => ?_⟩
  by_cases hT : T = 0
  · simp [hT]
  let ρ := ‖T‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hT
  let U := ∑ ξ ∈ F, ‖T.val ξ‖
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hlarge : d ≤ ρ⁻¹ * U
  · have hDU : d ≤ U / ρ := by
      rw [div_eq_inv_mul]
      exact hlarge
    have hρd : ρ * d ≤ U := by
      rw [mul_comm]
      exact (le_div_iff₀ hρ).mp hDU
    have hρU : ρ ≤ U / d := (le_div_iff₀ hd).2 hρd
    calc
      ‖φ (e * T * e)‖ ≤ ‖f‖ * ‖e * T * e‖ := f.le_opNorm _
      _ ≤ ‖f‖ * ρ := mul_le_mul_of_nonneg_left (norm_compress_le M F T) (norm_nonneg _)
      _ ≤ ‖f‖ * (U / d) := mul_le_mul_of_nonneg_left hρU (norm_nonneg _)
      _ = κ * U := by dsimp only [κ]; ring
      _ ≤ η * ρ + κ * U := le_add_of_nonneg_left (mul_nonneg hη.le hρ.le)
  · have hsmall : ρ⁻¹ * U < d := lt_of_not_ge hlarge
    let b := ((ρ⁻¹ : ℝ) : ℂ) • (e * T * e)
    have hscale : (ρ : ℂ) • b = e * T * e := by
      dsimp only [b]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_smul]
    have hnormb : ‖b‖ ≤ 1 := by
      dsimp only [b]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
      exact (mul_le_mul_of_nonneg_left (norm_compress_le M F T) (inv_nonneg.2 hρ.le)).trans_eq
        (inv_mul_cancel₀ hρ.ne')
    have he : IsStarProjection e := support_starProjection M F
    have hbe : b * e = b := by
      change ((((ρ⁻¹ : ℝ) : ℂ) • (e * T * e)) * e) = (((ρ⁻¹ : ℝ) : ℂ) • (e * T * e))
      rw [smul_mul_assoc, mul_assoc (e * T) e e, he.isIdempotentElem.eq]
    have heb : e * star b = star b := by
      simpa only [star_mul, he.isSelfAdjoint.star_eq] using congrArg star hbe
    have hstar0 : 0 ≤ star b * b := star_mul_self_nonneg _
    have hstar1 : star b * b ≤ 1 := by
      apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hstar0).mp
      rw [CStarRing.norm_star_mul_self]
      exact (mul_le_of_le_one_right (norm_nonneg _) hnormb).trans hnormb
    have hstare : star b * b ≤ e := by
      have hconj : e * (star b * b) * e = star b * b := by
        calc
          _ = (e * star b) * (b * e) := by simp only [mul_assoc]
          _ = _ := by rw [heb, hbe]
      calc
        _ = e * (star b * b) * e := hconj.symm
        _ ≤ e * 1 * e := by
          simpa only [he.isSelfAdjoint.star_eq] using star_right_conjugate_le_conjugate hstar1 e
        _ = e := by rw [mul_one, he.isIdempotentElem.eq]
    have hsum : (∑ ξ ∈ F, ‖b.val ξ‖) ≤ ρ⁻¹ * U := by
      change (∑ ξ ∈ F, ‖b.val ξ‖) ≤ ρ⁻¹ * (∑ ξ ∈ F, ‖T.val ξ‖)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun ξ hξ => ?_)
      change ‖((ρ⁻¹ : ℝ) : ℂ) • (e * T * e).val ξ‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
      exact mul_le_mul_of_nonneg_left (norm_compress_apply_le M T hξ) (inv_nonneg.2 hρ.le)
    have hmass : vectorMass M F (star b * b) < δ := by
      rw [vectorMass_star_mul_self]
      calc
        _ ≤ (∑ ξ ∈ F, ‖b.val ξ‖) ^ 2 := by
          rw [pow_two, Finset.sum_mul]
          refine Finset.sum_le_sum (fun ξ hξ => ?_)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun ξ _ => norm_nonneg (b.val ξ)) hξ) (norm_nonneg _)
        _ ≤ (ρ⁻¹ * U) ^ 2 := pow_le_pow_left₀
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hsum _
        _ < d ^ 2 := (sq_lt_sq₀ (mul_nonneg (inv_nonneg.2 hρ.le) hU) hd.le).mpr hsmall
        _ = δ := Real.sq_sqrt hδ.le
    have hφstar : ‖φ (star b * b)‖ < c ^ 2 := hthreshold _ ⟨hstar0, hstare⟩ hmass
    have hφb : ‖φ b‖ ≤ η := by
      have hroot₁ : Real.sqrt ‖φ (star b * b)‖ ≤ c :=
        (Real.sqrt_le_sqrt hφstar.le).trans_eq (Real.sqrt_sq hc.le)
      have hroot₂ : Real.sqrt ‖f‖ ≤ ‖f‖ + 1 := by
        nlinarith [Real.sq_sqrt (norm_nonneg f), sq_nonneg (Real.sqrt ‖f‖ - 1)]
      calc
        _ ≤ Real.sqrt ‖f‖ * Real.sqrt ‖φ (star b * b)‖ :=
          PositiveContinuousLinearMap.norm_map_le_sqrt_opNorm_mul φ b
        _ ≤ (‖f‖ + 1) * c := mul_le_mul hroot₂ hroot₁ (Real.sqrt_nonneg _) (by positivity)
        _ = η := by
          change (‖f‖ + 1) * (η / (‖f‖ + 1)) = η
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
    calc
      ‖φ (e * T * e)‖ = ρ * ‖φ b‖ := by
        rw [← hscale, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      _ ≤ η * ρ := by simpa only [mul_comm ρ η] using mul_le_mul_of_nonneg_left hφb hρ.le
      _ ≤ η * ρ + κ * U := le_add_of_nonneg_right (mul_nonneg hκ hU)

/-- A positive scalar functional that decays on decreasing effects is concrete
ultraweakly continuous. The only index shapes we need are sequences for the
faithful-tail contradiction and finite subsets of the represented Hilbert
space for the net that exhausts the unit. -/
theorem continuous_ultraweak_of_orderDecay (M : VonNeumannAlgebra H)
    (φ : M.toStarSubalgebra →P[ℂ] ℂ)
    (hseq : ∀ a : ℕ → M.toStarSubalgebra, Antitone a → (∀ n, a n ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun n => φ (a n)) atTop (𝓝 0))
    (hfin : ∀ a : Finset H → M.toStarSubalgebra, Antitone a → (∀ F, a F ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun F => φ (a F)) atTop (𝓝 0)) :
    Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => φ (wotToNorm M T)) := by
  let f : M.toStarSubalgebra →L[ℂ] ℂ := φ
  change Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => f (wotToNorm M T))
  apply continuous_ultraweak_of_mem_coefficientSpan_closure M f
  apply (Metric.mem_closure_iff (a := f)
    (s := (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ)))).mpr
  intro ε hε
  have hlim := hfin (fun F => 1 - support M F) (complement_support_antitone M)
    (fun F => sub_le_self _ (support_nonneg M F)) (complement_support_isGLB_zero M)
  let err (F : Finset H) := 2 * (Real.sqrt ‖φ (1 - support M F)‖ * Real.sqrt ‖f‖)
  have hnlim : Tendsto (fun F => ‖φ (1 - support M F)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hlim.norm
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, Real.sqrt_zero, zero_mul, mul_zero, Function.comp_def] using
      (((Real.continuous_sqrt.tendsto 0).comp hnlim).mul_const (Real.sqrt ‖f‖)).const_mul 2
  obtain ⟨F, hFerr⟩ := (herr.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  obtain ⟨κ, hκ, hc⟩ := exists_corner_mixed_bound M φ F
    (fun _ ht => exists_corner_threshold M φ F hseq ht) (show (0 : ℝ) < ε / 4 by positivity)
  have hmixed (T : M.toStarSubalgebra) :
      ‖f T‖ ≤ (ε / 2) * ‖T‖ + κ * ∑ ξ : F, ‖T.val (ξ : H)‖ := by
    have hferr := norm_positive_projection_compression_error φ (support M F) T
      (support_starProjection M F)
    calc
      _ ≤ ‖φ T - φ (support M F * T * support M F)‖ +
          ‖φ (support M F * T * support M F)‖ := by
        change ‖φ T‖ ≤ _
        simpa only [sub_add_cancel] using
          norm_add_le (φ T - φ (support M F * T * support M F)) (φ (support M F * T * support M F))
      _ ≤ _ := by
        rw [Finset.sum_coe_sort F (fun ξ => ‖T.val ξ‖)]
        have hh := add_le_add (hferr.trans (mul_le_mul_of_nonneg_right hFerr.le (norm_nonneg T))) (hc T)
        linarith
  obtain ⟨g, hg⟩ := exists_coefficient_norm_approximation M f
    (fun ξ : F => (ξ : H)) (half_pos hε).le hκ hmixed
  refine ⟨g.val, g.property, ?_⟩
  rw [dist_eq_norm f g.val]
  exact hg.trans_lt (half_lt_self hε)

end ExpectationGap.ConcretePositiveOrderNormality
