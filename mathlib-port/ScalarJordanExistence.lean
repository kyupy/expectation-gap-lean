import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Tactic.Linarith
/-!
# Scalar Jordan decomposition

The real extension is made on the subspace of pairs
`(a + t • 1, -a + t • 1)` in the product of two self-adjoint parts.
Positivity on the subspace follows from the C*-order bound `‖a‖ ≤ t`.
Riesz extension gives the two real positive pieces with exact total
mass; complexification recovers the original Hermitian functional.
-/

noncomputable section
open scoped ComplexOrder ComplexStarModule

namespace Candidate2ScalarJordan

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private abbrev SA (A : Type*) [CStarAlgebra A] := selfAdjoint A

private def pairEmbed (A : Type*) [CStarAlgebra A] : (SA A × ℝ) →ₗ[ℝ] (SA A × SA A) :=
  let s := (LinearMap.snd ℝ (SA A) ℝ).smulRight (1 : SA A)
  ((LinearMap.fst ℝ (SA A) ℝ) + s).prod (-(LinearMap.fst ℝ (SA A) ℝ) + s)

omit [PartialOrder A] [StarOrderedRing A] in
private theorem pairEmbed_apply (a : SA A) (t : ℝ) :
    pairEmbed A (a, t) = (a + t • 1, -a + t • 1) := rfl

omit [PartialOrder A] [StarOrderedRing A] in
private theorem pairEmbed_injective [Nontrivial A] :
    Function.Injective (pairEmbed A) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  rintro ⟨a, t⟩ ha
  have hs : a + t • (1 : SA A) = 0 ∧ -a + t • (1 : SA A) = 0 := by
    change pairEmbed A (a, t) = (0, 0) at ha
    rw [pairEmbed_apply] at ha
    exact Prod.mk.inj ha
  have hsum : (2 * t) • (1 : SA A) = 0 := calc
    _ = (a + t • (1 : SA A)) + (-a + t • (1 : SA A)) := by rw [mul_smul, two_smul]; abel
    _ = 0 := by rw [hs.1, hs.2, add_zero]
  have hone : (1 : SA A) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
  have ht : t = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hone)).resolve_left two_ne_zero
  have ha0 : a = 0 := by simpa only [ht, zero_smul, add_zero] using hs.1
  rw [show (a, t) = (0 : SA A × ℝ) from Prod.ext ha0 ht]
  exact Submodule.zero_mem _

private def pairCone (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    PointedCone ℝ (SA A × SA A) where
  carrier := {y | 0 ≤ (y.1 : A) ∧ 0 ≤ (y.2 : A)}
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
  smul_mem' := fun t _ hx ↦ ⟨smul_nonneg t.property hx.1, smul_nonneg t.property hx.2⟩

private theorem norm_le_of_pair_mem [Nontrivial A] (a : SA A) (t : ℝ)
    (h : pairEmbed A (a, t) ∈ pairCone A) : ‖a‖ ≤ t := by
  rw [pairEmbed_apply] at h
  change 0 ≤ (a : A) + t • (1 : A) ∧ 0 ≤ -(a : A) + t • (1 : A) at h
  have hlow : -(t • (1 : A)) ≤ (a : A) := by
    apply sub_nonneg.mp
    simpa only [sub_neg_eq_add] using h.1
  have hupp : (a : A) ≤ t • (1 : A) := by
    apply sub_nonneg.mp
    simpa only [sub_eq_add_neg, add_comm] using h.2
  have h2 : 0 ≤ (2 : ℝ) • (t • (1 : A)) := by
    rw [two_smul]
    convert add_nonneg h.1 h.2 using 1
    abel
  have h0 : 0 ≤ t • (1 : A) := nonneg_of_smul_nonneg_of_pos_left h2 two_pos
  rw [← Algebra.algebraMap_eq_smul_one] at h0
  have ht : 0 ≤ t := spectrum_nonneg_of_nonneg h0 (by
    rw [CFC.spectrum_algebraMap_eq (p := IsSelfAdjoint)]
    exact Set.mem_singleton _)
  change ‖(a : A)‖ ≤ t
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hlow hupp a.property
  simpa only [norm_neg, max_self, norm_smul, norm_one, mul_one, Real.norm_of_nonneg ht] using hn

private theorem pairCone_cofinal (y : SA A × SA A) :
    ∃ z : (pairEmbed A).range, (z : SA A × SA A) + y ∈ pairCone A := by
  let t := max ‖(y.1 : A)‖ ‖(y.2 : A)‖
  let z := pairEmbed A (0, t)
  have hsa (a : SA A) (ha : ‖(a : A)‖ ≤ t) : 0 ≤ t • (1 : A) + (a : A) := by
    have hneg : -(a : A) ≤ algebraMap ℝ A ‖(a : A)‖ := by
      simpa only [norm_neg] using a.property.neg.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hneg
    have h := hneg.trans (smul_le_smul_of_nonneg_right ha (zero_le_one : 0 ≤ (1 : A)))
    simpa only [sub_neg_eq_add] using sub_nonneg.mpr h
  refine ⟨⟨z, ⟨(0, t), rfl⟩⟩, ?_⟩
  change z + y ∈ pairCone A
  dsimp only [z]
  rw [pairEmbed_apply, neg_zero, zero_add]
  exact ⟨hsa _ (le_max_left _ _), hsa _ (le_max_right _ _)⟩

/-- Real Riesz extension on the self-adjoint part, with exact mass.
The scalar `C` can be any bound for the real functional. -/
theorem exists_real_positive_split [Nontrivial A] (f : SA A →ₗ[ℝ] ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a : SA A, |f a| ≤ C * ‖a‖) :
    ∃ p m : SA A →ₗ[ℝ] ℝ,
      (∀ a : SA A, 0 ≤ (a : A) → 0 ≤ p a) ∧ (∀ a : SA A, 0 ≤ (a : A) → 0 ≤ m a) ∧
        (∀ a : SA A, f a = p a - m a) ∧ p 1 + m 1 = C := by
  let E := SA A
  let e := LinearEquiv.ofInjective (pairEmbed A) pairEmbed_injective
  let K : (E × ℝ) →ₗ[ℝ] ℝ := f.comp (LinearMap.fst ℝ E ℝ) + C • LinearMap.snd ℝ E ℝ
  let L : (pairEmbed A).range →ₗ[ℝ] ℝ := K.comp e.symm.toLinearMap
  let P : (E × E) →ₗ.[ℝ] ℝ := ⟨(pairEmbed A).range, L⟩
  have hpos (y : P.domain) (hy : (y : E × E) ∈ pairCone A) : 0 ≤ P y := by
    obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective y
    change 0 ≤ K (e.symm (e (a, t)))
    rw [e.symm_apply_apply]
    change 0 ≤ f a + C * t
    have hnorm := norm_le_of_pair_mem a t hy
    have hbound := (hf a).trans (mul_le_mul_of_nonneg_left hnorm hC)
    linarith only [(abs_le.mp hbound).1]
  obtain ⟨G, hG, hpG⟩ := riesz_extension (pairCone A) P hpos pairCone_cofinal
  have heval (a : E) (t : ℝ) : G (a + t • 1, -a + t • 1) = f a + C * t := by
    have h := hG (e (a, t))
    change G (pairEmbed A (a, t)) = K (e.symm (e (a, t))) at h
    rw [e.symm_apply_apply, pairEmbed_apply] at h
    exact h
  let p := G.comp (LinearMap.inl ℝ E E)
  let m := G.comp (LinearMap.inr ℝ E E)
  refine ⟨p, m, fun a ha ↦ hpG (a, 0) ⟨ha, le_rfl⟩,
    fun a ha ↦ hpG (0, a) ⟨le_rfl, ha⟩, ?_, ?_⟩
  · intro a
    change f a = G (a, 0) - G (0, a)
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
    simpa only [zero_smul, add_zero, mul_zero] using (heval a 0).symm
  · change G (1, 0) + G (0, 1) = C
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    simpa only [map_zero, one_smul, neg_zero, zero_add, mul_one] using heval 0 1

/-- Complexification of a real-linear functional on the self-adjoint part. -/
def complexify (p : SA A →ₗ[ℝ] ℝ) : A →ₗ[ℂ] ℂ where
  toFun x := ⟨p (realPart x), p (imaginaryPart x)⟩
  map_add' x y := Complex.ext (by simp only [map_add, Complex.add_re])
    (by simp only [map_add, Complex.add_im])
  map_smul' z x := by
    apply Complex.ext
    · simp only [realPart_smul, map_sub, map_smul, smul_eq_mul, RingHom.id_apply, Complex.mul_re]
    · simp only [imaginaryPart_smul, map_add, map_smul, smul_eq_mul, RingHom.id_apply, Complex.mul_im]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem complexify_coe (p : SA A →ₗ[ℝ] ℝ) (a : SA A) :
    complexify p (a : A) = (p a : ℂ) := by
  apply Complex.ext
  · change p (realPart (a : A)) = p a
    rw [selfAdjoint.realPart_coe]
  · change p (imaginaryPart (a : A)) = 0
    rw [selfAdjoint.imaginaryPart_coe, map_zero]

/-- Complexifying a real positive functional is positive on the
original algebra, not only on its real self-adjoint part. -/
def positiveComplexify (p : SA A →ₗ[ℝ] ℝ) (hp : ∀ a : SA A, 0 ≤ (a : A) → 0 ≤ p a) :
    A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (complexify p) (by
  intro x hx
  let a : SA A := ⟨x, (IsSelfAdjoint.of_nonneg hx).star_eq⟩
  change 0 ≤ complexify p (a : A)
  rw [complexify_coe]
  exact Complex.le_def.mpr ⟨hp a hx, rfl⟩)

@[simp]
theorem positiveComplexify_coe (p : SA A →ₗ[ℝ] ℝ)
    (hp : ∀ a : SA A, 0 ≤ (a : A) → 0 ≤ p a) (a : SA A) :
    positiveComplexify p hp (a : A) = (p a : ℂ) := complexify_coe _ _

private theorem norm_of_positive_value {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re :=
  congrArg Complex.re (Complex.norm_of_nonneg' hz)

private theorem norm_positive_apply_le (p : A →ₚ[ℂ] ℂ) (x : A) :
    ‖p x‖ ≤ (p 1).re * ‖x‖ := by
  have h1 : 0 ≤ p 1 := p.map_nonneg zero_le_one
  have h1r : 0 ≤ (p 1).re := (Complex.le_def.mp h1).1
  have hs : 0 ≤ p (star x * x) := p.map_nonneg (star_mul_self_nonneg x)
  have h := (Complex.le_def.mp (p.monotone' (CStarAlgebra.star_mul_le_algebraMap_norm_sq x))).1
  change (p (star x * x)).re ≤ (p (algebraMap ℝ A (‖x‖ ^ 2))).re at h
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul] at h
  have hsle : (p (star x * x)).re ≤ ‖x‖ ^ 2 * (p 1).re := by
    simpa only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  calc
    _ ≤ Real.sqrt ‖p 1‖ * Real.sqrt ‖p (star x * x)‖ := by
      simpa only [star_one, one_mul] using PositiveLinearMap.norm_map_star_mul_le p 1 x
    _ = Real.sqrt (p 1).re * Real.sqrt (p (star x * x)).re := by
      rw [norm_of_positive_value h1, norm_of_positive_value hs]
    _ ≤ Real.sqrt (p 1).re * Real.sqrt (‖x‖ ^ 2 * (p 1).re) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsle) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg x)]
      rw [← mul_assoc, mul_comm (Real.sqrt (p 1).re) ‖x‖, mul_assoc,
        Real.mul_self_sqrt h1r, mul_comm]

/-- Regard an actual scalar positive linear map as positive and bounded. -/
def toPositiveContinuous (p : A →ₚ[ℂ] ℂ) : A →P[ℂ] ℂ where
  toPositiveLinearMap := p
  cont := (p.toLinearMap.mkContinuous ((p 1).re) (norm_positive_apply_le p)).continuous

@[simp]
theorem toPositiveContinuous_apply (p : A →ₚ[ℂ] ℂ) (x : A) :
    toPositiveContinuous p x = p x := rfl

omit [PartialOrder A] [StarOrderedRing A] in
private theorem real_on_selfAdjoint (f : A →L[ℂ] ℂ) (hf : ∀ x : A, f (star x) = star (f x))
    (a : SA A) : ((f (a : A)).re : ℂ) = f (a : A) := by
  have h := hf (a : A)
  rw [a.property.star_eq] at h
  exact Complex.conj_eq_iff_re.mp h.symm

/-- A bounded Hermitian scalar functional has a norm-additive positive
decomposition, with its exact norm as the sum of the two masses. -/
theorem exists_jordan_split (f : A →L[ℂ] ℂ) (hf : ∀ x : A, f (star x) = star (f x)) :
    ∃ p m : A →P[ℂ] ℂ, (∀ x : A, f x = p x - m x) ∧
      (p 1).re + (m 1).re = ‖f‖ ∧
      ‖(p : A →L[ℂ] ℂ)‖ + ‖(m : A →L[ℂ] ℂ)‖ = ‖f‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h : f = 0 := by
      ext x
      rw [Subsingleton.elim x 0, map_zero, zero_apply]
    subst f
    exact ⟨0, 0, by simp, by simp, by simp⟩
  let fsa : SA A →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp
    ((f.restrictScalars ℝ).toLinearMap.comp (selfAdjoint.submodule ℝ A).subtype)
  have hbound (a : SA A) : |fsa a| ≤ ‖f‖ * ‖a‖ := by
    change |(f (a : A)).re| ≤ ‖f‖ * ‖(a : A)‖
    exact (Complex.abs_re_le_norm _).trans (f.le_opNorm _)
  obtain ⟨u, v, hu, hv, huv, hmass⟩ := exists_real_positive_split fsa ‖f‖ (norm_nonneg _) hbound
  let p := toPositiveContinuous (positiveComplexify u hu)
  let m := toPositiveContinuous (positiveComplexify v hv)
  have hsa (a : SA A) : f (a : A) = p (a : A) - m (a : A) := by
    change f (a : A) = positiveComplexify u hu (a : A) - positiveComplexify v hv (a : A)
    rw [positiveComplexify_coe, positiveComplexify_coe, ← Complex.ofReal_sub, ← huv a]
    exact (real_on_selfAdjoint f hf a).symm
  have hmass' : (p 1).re + (m 1).re = ‖f‖ := by
    change (positiveComplexify u hu ((1 : SA A) : A)).re +
      (positiveComplexify v hv ((1 : SA A) : A)).re = ‖f‖
    simpa only [positiveComplexify_coe, Complex.ofReal_re] using hmass
  have hnorm (w : A →P[ℂ] ℂ) : ‖(w : A →L[ℂ] ℂ)‖ = (w 1).re :=
    congrArg Complex.re (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one w)
  refine ⟨p, m, ?_, hmass', ?_⟩
  · intro x
    rw [← realPart_add_I_smul_imaginaryPart x]
    simp only [map_add, map_smul, hsa, smul_sub]
    abel
  · rw [hnorm p, hnorm m, hmass']

private theorem exists_unit_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hnr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnr
  refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hnr]
  · rw [div_mul_eq_mul_div, show star z * z = (‖z‖ : ℂ) ^ 2 from Complex.conj_mul' z,
      pow_two, mul_div_cancel_right₀ _ hn]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem re_realPart_apply (f : A →L[ℂ] ℂ) (hf : ∀ x : A, f (star x) = star (f x))
    (x : A) : (f (realPart x : A)).re = (f x).re := by
  rw [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, hf]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.star_def, Complex.conj_re, zero_mul, sub_zero]
  ring

omit [PartialOrder A] [StarOrderedRing A] in
/-- The norm of a Hermitian functional is approached by real values on
self-adjoint contractions. Rotate any almost norming vector by its phase. -/
theorem exists_selfadjoint_near_norm (f : A →L[ℂ] ℂ) (hf : ∀ x : A, f (star x) = star (f x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : SA A, ‖a‖ ≤ 1 ∧ ‖f‖ - ε < (f (a : A)).re := by
  obtain ⟨x, hx, hfx⟩ := f.exists_lt_apply_of_lt_opNorm (sub_lt_self _ hε)
  obtain ⟨u, hu1, huz⟩ := exists_unit_phase (f x)
  refine ⟨realPart (u • x), (realPart.norm_le _).trans ?_, ?_⟩
  · simpa only [norm_smul, hu1, one_mul] using hx.le
  · simpa only [re_realPart_apply f hf, map_smul, smul_eq_mul, huz, Complex.ofReal_re] using hfx

private theorem selfadjoint_le_one (a : SA A) (ha : ‖a‖ ≤ 1) : (a : A) ≤ 1 := calc
  _ ≤ algebraMap ℝ A ‖(a : A)‖ := a.property.le_algebraMap_norm_self
  _ = ‖(a : A)‖ • (1 : A) := Algebra.algebraMap_eq_smul_one _
  _ ≤ (1 : ℝ) • (1 : A) := smul_le_smul_of_nonneg_right (show ‖(a : A)‖ ≤ 1 from ha) zero_le_one
  _ = _ := one_smul _ _

private theorem half_translate_effect (a : SA A) (ha : ‖a‖ ≤ 1) :
    0 ≤ (1 / 2 : ℝ) • ((a : A) + 1) ∧ (1 / 2 : ℝ) • ((a : A) + 1) ≤ 1 := by
  have hneg : -(a : A) ≤ 1 := selfadjoint_le_one (-a) (by rwa [norm_neg])
  have hpos : 0 ≤ (a : A) + 1 := by
    simpa only [sub_neg_eq_add, add_comm] using sub_nonneg.mpr hneg
  have hle : (a : A) + 1 ≤ (2 : ℝ) • (1 : A) := by
    rw [two_smul]
    exact add_le_add (selfadjoint_le_one a ha) le_rfl
  refine ⟨smul_nonneg (by norm_num) hpos, ?_⟩
  refine (smul_le_smul_of_nonneg_left hle (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- The positive Jordan mass is arbitrarily closely witnessed by effects.
A maximizing effect need not be present in a general C*-algebra. -/
theorem jordan_near_effect (f : A →L[ℂ] ℂ) (hf : ∀ x : A, f (star x) = star (f x))
    (p m : A →P[ℂ] ℂ) (hsplit : ∀ x : A, f x = p x - m x)
    (hmass : (p 1).re + (m 1).re = ‖f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : A, 0 ≤ x ∧ x ≤ 1 ∧ (p 1).re - ε < (f x).re := by
  obtain ⟨a, ha, hfa⟩ := exists_selfadjoint_near_norm f hf (ε := 2 * ε) (by positivity)
  let x := (1 / 2 : ℝ) • ((a : A) + 1)
  have hx : 0 ≤ x ∧ x ≤ 1 := half_translate_effect a ha
  have hfx : (f x).re = ((f (a : A)).re + (f 1).re) / 2 := by
    dsimp only [x]
    rw [← Complex.coe_smul, map_smul, map_add, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, zero_mul, sub_zero]
    ring
  have hf1 : (f 1).re = (p 1).re - (m 1).re := by rw [hsplit, Complex.sub_re]
  exact ⟨x, hx.1, hx.2, by linarith only [hfa, hfx, hf1, hmass]⟩

/-- The exact positive mass is the least upper bound of real values
on effects. No attainment or normality is assumed here. -/
theorem jordan_effect_isLUB (f : A →L[ℂ] ℂ) (hf : ∀ x : A, f (star x) = star (f x))
    (p m : A →P[ℂ] ℂ) (hsplit : ∀ x : A, f x = p x - m x)
    (hmass : (p 1).re + (m 1).re = ‖f‖) :
    IsLUB {r : ℝ | ∃ x : A, 0 ≤ x ∧ x ≤ 1 ∧ r = (f x).re} (p 1).re := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx0, hx1, rfl⟩
    rw [hsplit, Complex.sub_re]
    have hm : 0 ≤ (m x).re := (Complex.le_def.mp (m.map_nonneg hx0)).1
    have hp : (p x).re ≤ (p 1).re := (Complex.le_def.mp (p.mono hx1)).1
    linarith only [hm, hp]
  · intro b hb
    by_contra! h
    obtain ⟨x, hx0, hx1, hfx⟩ := jordan_near_effect f hf p m hsplit hmass
      (ε := ((p 1).re - b) / 2) (by linarith)
    have hbx : (f x).re ≤ b := hb ⟨x, hx0, hx1, rfl⟩
    linarith

/-- A genuine norm-additive scalar Jordan decomposition, together with
the near-maximizing effects used by `NormalJordanCompression`. -/
theorem exists_jordan_split_with_near_effects (f : A →L[ℂ] ℂ)
    (hf : ∀ x : A, f (star x) = star (f x)) :
    ∃ p m : A →P[ℂ] ℂ, (∀ x : A, f x = p x - m x) ∧
      (p 1).re + (m 1).re = ‖f‖ ∧ ‖(p : A →L[ℂ] ℂ)‖ + ‖(m : A →L[ℂ] ℂ)‖ = ‖f‖ ∧
      (∀ ε : ℝ, 0 < ε → ∃ x : A, 0 ≤ x ∧ x ≤ 1 ∧ (p 1).re - ε < (f x).re) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x : A, 0 ≤ x ∧ x ≤ 1 ∧ (m 1).re - ε < (-f x).re) := by
  obtain ⟨p, m, hs, hmass, hnorm⟩ := exists_jordan_split f hf
  refine ⟨p, m, hs, hmass, hnorm, fun _ hε ↦ jordan_near_effect f hf p m hs hmass hε, ?_⟩
  have hf' (x : A) : (-f) (star x) = star ((-f) x) := by
    simp only [neg_apply, hf, star_neg]
  have hs' (x : A) : (-f) x = m x - p x := by simp only [neg_apply, hs, neg_sub]
  have hm' : (m 1).re + (p 1).re = ‖-f‖ := by rw [norm_neg, add_comm, hmass]
  intro ε hε
  simpa only [neg_apply] using jordan_near_effect (-f) hf' m p hs' hm' hε

end Candidate2ScalarJordan
