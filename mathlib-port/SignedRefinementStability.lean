import NormalJordanCompression
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Tactic.Linarith

/-!
# Signed refinement stability

A coarse negative support effect gives a quantitative bound for replacing
each coarse signed functional by a sum of finer signed functionals.
The signed functional and its Jordan support identities are hypotheses;
the norm and square-root estimates are proved on the actual C*-algebra.
-/

noncomputable section
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Candidate2SignedRefinement

variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The mass of a positive functional is its value at one. -/
def mass (f : A →ₚ[ℂ] ℂ) : ℝ := (f 1).re

theorem mass_nonneg (f : A →ₚ[ℂ] ℂ) : 0 ≤ mass f := (Complex.le_def.mp (f.map_nonneg zero_le_one)).1

omit [StarOrderedRing A] in
private theorem real_value_nonneg (f : A →ₚ[ℂ] ℂ) {x : A} (hx : 0 ≤ x) : 0 ≤ (f x).re :=
  (Complex.le_def.mp (f.map_nonneg hx)).1

private theorem moment_mul_le (f : A →ₚ[ℂ] ℂ) (x q : A) :
    (f (star (x * q) * (x * q))).re ≤ ‖x‖ ^ 2 * (f (star q * q)).re := by
  have h : star (x * q) * (x * q) ≤ ‖x‖ ^ 2 • (star q * q) := calc
    _ = star q * (star x * x) * q := by simp only [star_mul, mul_assoc]
    _ ≤ star q * algebraMap ℝ A (‖x‖ ^ 2) * q :=
      star_left_conjugate_le_conjugate (CStarAlgebra.star_mul_le_algebraMap_norm_sq x) q
    _ = _ := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have he := (Complex.le_def.mp (f.monotone' h)).1
  change (f (star (x * q) * (x * q))).re ≤ (f (‖x‖ ^ 2 • (star q * q))).re at he
  rw [← Complex.coe_smul, map_smul] at he
  simpa only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using he

private theorem cs_real_values (f : A →ₚ[ℂ] ℂ) (u v : A) :
    ‖f (star u * v)‖ ≤ Real.sqrt (f (star u * u)).re * Real.sqrt (f (star v * v)).re := by
  simpa only [PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS] using
    (norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS u) (f.toPreGNS v))

/-- Inserting an operator between two form vectors costs at most its norm. -/
theorem norm_weighted_coefficient_le (f : A →ₚ[ℂ] ℂ) (p x q : A) :
    ‖f (star p * x * q)‖ ≤ ‖x‖ * Real.sqrt (f (star p * p)).re *
      Real.sqrt (f (star q * q)).re := by
  rw [mul_assoc]
  calc
    _ ≤ Real.sqrt (f (star p * p)).re * Real.sqrt (f (star (x * q) * (x * q))).re :=
      cs_real_values f p (x * q)
    _ ≤ Real.sqrt (f (star p * p)).re * Real.sqrt (‖x‖ ^ 2 * (f (star q * q)).re) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (moment_mul_le f x q)) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg _)]; ac_rfl

private theorem norm_value_le (f : A →ₚ[ℂ] ℂ) (x : A) : ‖f x‖ ≤ mass f * ‖x‖ := by
  calc
    _ ≤ ‖x‖ * Real.sqrt (mass f) * Real.sqrt (mass f) := by
      simpa only [star_one, one_mul, mul_one, mass] using norm_weighted_coefficient_le f 1 x 1
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (mass_nonneg f), mul_comm]

/-- The same positive functional viewed as a bounded complex-linear map. -/
def bounded (f : A →ₚ[ℂ] ℂ) : A →L[ℂ] ℂ :=
  f.toLinearMap.mkContinuous (mass f) (norm_value_le f)

@[simp]
theorem bounded_apply (f : A →ₚ[ℂ] ℂ) (x : A) : bounded f x = f x := rfl

private theorem sq_value_le (f : A →ₚ[ℂ] ℂ) (q : A) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (f (star q * q)).re ≤ (f q).re := by
  rw [(IsSelfAdjoint.of_nonneg hq0).star_eq]
  exact (Complex.le_def.mp (f.monotone' (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hq0
    ((CStarAlgebra.norm_le_one_iff_of_nonneg q hq0).2 hq1)))).1

/-- The bounded form has norm equal to its positive mass. -/
theorem norm_bounded_eq_mass (f : A →ₚ[ℂ] ℂ) : ‖bounded f‖ = mass f := by
  apply le_antisymm
  · exact (bounded f).opNorm_le_bound (mass_nonneg f) fun x ↦ norm_value_le f x
  · have hunit : ‖(1 : A)‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ zero_le_one).mpr le_rfl
    exact (Complex.re_le_norm (f 1)).trans <|
      ((bounded f).le_opNorm (1 : A)).trans (mul_le_of_le_one_right (norm_nonneg _) hunit)

/-- Compressing the argument of a positive functional costs at most its mass on the effect. -/
theorem norm_sandwich_value_le (f : A →ₚ[ℂ] ℂ) (q x : A) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖f (q * x * q)‖ ≤ (f q).re * ‖x‖ := by
  have hq := (IsSelfAdjoint.of_nonneg hq0).star_eq
  have hs := Real.sqrt_le_sqrt (sq_value_le f q hq0 hq1)
  calc
    _ ≤ ‖x‖ * Real.sqrt (f (star q * q)).re * Real.sqrt (f (star q * q)).re := by
      simpa only [hq] using norm_weighted_coefficient_le f q x q
    _ ≤ ‖x‖ * Real.sqrt (f q).re * Real.sqrt (f q).re := by gcongr
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (real_value_nonneg f hq0), mul_comm]

/-- Changing the argument to its effect-compression, measured uniformly
in the input norm, costs a square root of the discarded mass. -/
theorem norm_sub_sandwich_value_le (f : A →ₚ[ℂ] ℂ) (q x : A) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖f x - f (q * x * q)‖ ≤ 2 * Real.sqrt ((f (1 - q)).re * mass f) * ‖x‖ := by
  let c := 1 - q
  have hc0 : 0 ≤ c := sub_nonneg.mpr hq1
  have hc1 : c ≤ 1 := sub_le_self 1 hq0
  have hq : star q = q := (IsSelfAdjoint.of_nonneg hq0).star_eq
  have hc : star c = c := (IsSelfAdjoint.of_nonneg hc0).star_eq
  have hcS := Real.sqrt_le_sqrt (sq_value_le f c hc0 hc1)
  have hqS : Real.sqrt (f (star q * q)).re ≤ Real.sqrt (mass f) :=
    Real.sqrt_le_sqrt ((sq_value_le f q hq0 hq1).trans (Complex.le_def.mp (f.monotone' hq1)).1)
  have hL : ‖f (c * x)‖ ≤ ‖x‖ * Real.sqrt (f c).re * Real.sqrt (mass f) := calc
    _ ≤ ‖x‖ * Real.sqrt (f (star c * c)).re * Real.sqrt (mass f) := by
      simpa only [hc, star_one, mul_one, one_mul, mass] using norm_weighted_coefficient_le f c x 1
    _ ≤ _ := by gcongr
  have hR : ‖f (q * x * c)‖ ≤ ‖x‖ * Real.sqrt (mass f) * Real.sqrt (f c).re := calc
    _ ≤ ‖x‖ * Real.sqrt (f (star q * q)).re * Real.sqrt (f (star c * c)).re := by
      simpa only [hq] using norm_weighted_coefficient_le f q x c
    _ ≤ _ := by gcongr
  have hs : x - q * x * q = c * x + q * x * c := by
    change x - q * x * q = (1 - q) * x + q * x * (1 - q)
    simp only [sub_mul, one_mul, mul_sub, mul_one, sub_add_sub_cancel]
  rw [← map_sub, hs, map_add]
  calc
    _ ≤ ‖f (c * x)‖ + ‖f (q * x * c)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hL hR |>.trans_eq <| by
      change ‖x‖ * Real.sqrt (f c).re * Real.sqrt (mass f) +
        ‖x‖ * Real.sqrt (mass f) * Real.sqrt (f c).re =
        2 * Real.sqrt ((f c).re * mass f) * ‖x‖
      rw [Real.sqrt_mul (real_value_nonneg f hc0)]
      ring

/-- The negative mass gained by refinement, on one coarse cell. -/
def gap (m b : A →ₚ[ℂ] ℂ) : ℝ := mass b - mass m

omit [StarOrderedRing A] in
/-- Within one coarse cell the lost positive and negative masses exactly
account for the refined negative mass excess. -/
theorem gap_identity (p m a b : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x : A, p x - m x = a x - b x) (q : A)
    (hp : p q = 0) (hm : m (1 - q) = 0) :
    gap m b = (b (1 - q)).re + (a q).re := by
  have hmq : m q = m 1 := by
    have h := hm
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have he := congrArg Complex.re (hsplit q)
  rw [hp, hmq, Complex.sub_re, Complex.sub_re, Complex.zero_re] at he
  unfold gap mass
  rw [map_sub, Complex.sub_re]
  linarith

/-- A local operator-norm estimate for a coarse split and its refinement.
The negative support may be any effect giving the exact null identities. -/
theorem local_refinement_error (p m a b : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x : A, p x - m x = a x - b x) (q : A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : p q = 0) (hm : m (1 - q) = 0) :
    0 ≤ gap m b ∧
      ‖bounded a - bounded p‖ ≤
        gap m b + 2 * Real.sqrt (gap m b * mass b) := by
  have hδ := gap_identity p m a b hsplit q hp hm
  have h0 : 0 ≤ (b (1 - q)).re := real_value_nonneg b (sub_nonneg.mpr hq1)
  have ha : 0 ≤ (a q).re := real_value_nonneg a hq0
  have hd0 : 0 ≤ gap m b := hδ ▸ add_nonneg h0 ha
  refine ⟨hd0, ?_⟩
  have hpL := (ExpectationGapCompression.null_effect_mul p hq0 hq1 hp).1
  obtain ⟨hmL, hmR⟩ := ExpectationGapCompression.null_effect_mul m (sub_nonneg.mpr hq1)
    (sub_le_self 1 hq0) hm
  have hL (x : A) : m (q * x) = m x := by
    have h := hmL x
    rw [sub_mul, one_mul, map_sub, sub_eq_zero] at h
    exact h.symm
  have hR (x : A) : m (x * q) = m x := by
    have h := hmR x
    rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h
    exact h.symm
  have hmcomp (x : A) : m x = b (q * x * q) - a (q * x * q) := by
    have hs := hsplit (q * x * q)
    have hp0 : p (q * x * q) = 0 := by rw [mul_assoc]; exact hpL _
    rw [hp0, hR, hL, zero_sub] at hs
    simpa only [neg_neg, neg_sub] using congrArg (fun z : ℂ ↦ -z) hs
  have hmain : 0 ≤ gap m b + 2 * Real.sqrt (gap m b * mass b) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hmain fun x ↦ ?_
  change ‖a x - p x‖ ≤ _
  have he : a x - p x = b x - m x := sub_eq_sub_iff_add_eq_add.mpr
    ((sub_eq_sub_iff_add_eq_add.mp (hsplit x)).symm.trans (add_comm _ _))
  rw [he, hmcomp]
  calc
    _ = ‖(b x - b (q * x * q)) + a (q * x * q)‖ := by congr 1; ring
    _ ≤ ‖b x - b (q * x * q)‖ + ‖a (q * x * q)‖ := norm_add_le _ _
    _ ≤ (2 * Real.sqrt ((b (1 - q)).re * mass b)) * ‖x‖ + (a q).re * ‖x‖ :=
      add_le_add (norm_sub_sandwich_value_le b q x hq0 hq1) (norm_sandwich_value_le a q x hq0 hq1)
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [add_comm]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
      · rw [hδ]
        exact le_add_of_nonneg_left h0
      · exact mul_le_mul_of_nonneg_right (by rw [hδ]; exact le_add_of_nonneg_right ha) (mass_nonneg b)

/-- Summing the local bounds and applying scalar Cauchy–Schwarz controls
the change of the positive part by the total negative mass excess. -/
theorem finite_refinement_error (s : Finset I) (p m a b : I → A →ₚ[ℂ] ℂ) (q : I → A)
    (hsplit : ∀ i x, p i x - m i x = a i x - b i x)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hp : ∀ i, p i (q i) = 0)
    (hm : ∀ i, m i (1 - q i) = 0) :
    ‖(∑ i ∈ s, bounded (a i)) - ∑ i ∈ s, bounded (p i)‖ ≤
      (∑ i ∈ s, gap (m i) (b i)) +
        2 * Real.sqrt ((∑ i ∈ s, gap (m i) (b i)) * ∑ i ∈ s, mass (b i)) := by
  have hlocal i := local_refinement_error (p i) (m i) (a i) (b i) (hsplit i) (q i)
    (hq0 i) (hq1 i) (hp i) (hm i)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖bounded (a i) - bounded (p i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (gap (m i) (b i) + 2 * Real.sqrt (gap (m i) (b i) * mass (b i))) :=
      Finset.sum_le_sum fun i _ ↦ (hlocal i).2
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      have hsqrt (i : I) : Real.sqrt (gap (m i) (b i) * mass (b i)) =
          Real.sqrt (gap (m i) (b i)) * Real.sqrt (mass (b i)) :=
        Real.sqrt_mul (hlocal i).1 _
      have hsqrt_sum := Real.sqrt_mul (Finset.sum_nonneg (fun i (_ : i ∈ s) ↦ (hlocal i).1))
        (∑ i ∈ s, mass (b i))
      simpa only [hsqrt, hsqrt_sum] using
        Real.sum_sqrt_mul_sqrt_le (f := fun i ↦ gap (m i) (b i)) (g := fun i ↦ mass (b i)) s
          (fun i ↦ (hlocal i).1) (fun i ↦ mass_nonneg (b i))

/-- If the coarse partition nearly maximizes negative mass, every
refinement covered by those mass bounds has a uniform norm estimate. -/
theorem near_maximal_refinement_error (s : Finset I) (p m a b : I → A →ₚ[ℂ] ℂ) (q : I → A)
    (hsplit : ∀ i x, p i x - m i x = a i x - b i x)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hp : ∀ i, p i (q i) = 0)
    (hm : ∀ i, m i (1 - q i) = 0) {κ M : ℝ}
    (hκ : (∑ i ∈ s, gap (m i) (b i)) ≤ κ) (hM : (∑ i ∈ s, mass (b i)) ≤ M) :
    ‖(∑ i ∈ s, bounded (a i)) - ∑ i ∈ s, bounded (p i)‖ ≤ κ + 2 * Real.sqrt (κ * M) := by
  have hκ0 := (Finset.sum_nonneg fun i (_ : i ∈ s) ↦
    (local_refinement_error (p i) (m i) (a i) (b i) (hsplit i) (q i)
      (hq0 i) (hq1 i) (hp i) (hm i)).1).trans hκ
  have hB0 : 0 ≤ ∑ i ∈ s, mass (b i) := Finset.sum_nonneg fun i _ ↦ mass_nonneg (b i)
  exact (finite_refinement_error s p m a b q hsplit hq0 hq1 hp hm).trans <|
    add_le_add hκ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hκ hM hB0 hκ0)) zero_le_two)

end Candidate2SignedRefinement
