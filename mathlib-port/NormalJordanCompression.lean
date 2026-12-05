import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Tactic.Linarith

/-! Compression of a scalar Jordan decomposition at a maximizing effect. -/
open scoped ComplexOrder

namespace ExpectationGapCompression

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem complex_eq_zero_of_nonneg_re_eq_zero {z : ℂ}
    (hz : 0 ≤ z) (hre : z.re = 0) : z = 0 := by
  apply Complex.ext
  · simpa only [Complex.zero_re] using hre
  · simpa only [Complex.zero_im] using (Complex.le_def.mp hz).2.symm

/-- A null effect annihilates both sides for a positive functional. -/
theorem null_effect_mul (p : A →ₚ[ℂ] ℂ) {a : A}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha : p a = 0) :
    (∀ x : A, p (a * x) = 0) ∧ (∀ x : A, p (x * a) = 0) := by
  have hstar : star a = a := (IsSelfAdjoint.of_nonneg ha0).star_eq
  have hsq0 : 0 ≤ a * a := by
    simpa only [hstar] using (star_mul_self_nonneg a)
  have hnorm : ‖a‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).2 ha1
  have hsqa : a * a ≤ a := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha0 hnorm
  have hsq : p (a * a) = 0 :=
    le_antisymm (by
      have h : p (a * a) ≤ p a := p.monotone' hsqa
      rwa [ha] at h) (p.map_nonneg hsq0)
  constructor
  · intro x
    have hz : ‖p (a * x)‖ ≤ 0 := by
      simpa [hstar, hsq] using (PositiveLinearMap.norm_map_star_mul_le p a x)
    exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  · intro x
    have hz : ‖p (x * a)‖ ≤ 0 := by
      simpa [hstar, hsq] using (PositiveLinearMap.norm_map_mul_star_le p x a)
    exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

/-- The ordinary Jordan pieces are the compressions at any maximizing effect. -/
theorem compression_of_maximizing_effect
    (f : A →L[ℂ] ℂ) (p m : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x : A, f x = p x - m x) (e : A)
    (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hmax : ∀ x : A, 0 ≤ x → x ≤ 1 → (f x).re ≤ (f e).re)
    (hnear : ∀ ε : ℝ, 0 < ε →
      ∃ x : A, 0 ≤ x ∧ x ≤ 1 ∧ (p 1).re - ε < (f x).re) :
    p (1 - e) = 0 ∧ m e = 0 ∧
      (∀ x : A, f (e * x * e) = p x) ∧
      (∀ x : A, -f ((1 - e) * x * (1 - e)) = m x) := by
  have hc0 : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have hc1 : 1 - e ≤ 1 := sub_le_self _ he0
  have hpPos : 0 ≤ p (1 - e) := p.map_nonneg hc0
  have hmPos : 0 ≤ m e := m.map_nonneg he0
  have hpRe : 0 ≤ (p (1 - e)).re := by
    simpa only [Complex.zero_re] using (Complex.le_def.mp hpPos).1
  have hmRe : 0 ≤ (m e).re := by
    simpa only [Complex.zero_re] using (Complex.le_def.mp hmPos).1
  have hpSub : (p (1 - e)).re = (p 1).re - (p e).re := by
    rw [map_sub, Complex.sub_re]
  have hfSub : (f e).re = (p e).re - (m e).re := by
    rw [hsplit, Complex.sub_re]
  have hvalue : (f e).re = (p 1).re := by
    apply le_antisymm
    · linarith
    · by_contra H
      have hlt : (f e).re < (p 1).re := lt_of_not_ge H
      obtain ⟨x, hx0, hx1, hx⟩ :=
        hnear (((p 1).re - (f e).re) / 2) (by linarith)
      have hxe := hmax x hx0 hx1
      linarith
  have hpNull : p (1 - e) = 0 := complex_eq_zero_of_nonneg_re_eq_zero hpPos (by linarith)
  have hmNull : m e = 0 := complex_eq_zero_of_nonneg_re_eq_zero hmPos (by linarith)
  obtain ⟨hpNullL, hpNullR⟩ := null_effect_mul p hc0 hc1 hpNull
  obtain ⟨hmNullL, hmNullR⟩ := null_effect_mul m he0 he1 hmNull
  have hpL (x : A) : p (e * x) = p x := by
    have h : p x - p (e * x) = 0 := by
      simpa only [sub_mul, one_mul, map_sub] using hpNullL x
    exact (sub_eq_zero.mp h).symm
  have hpR (x : A) : p (x * e) = p x := by
    have h : p x - p (x * e) = 0 := by
      simpa only [mul_sub, mul_one, map_sub] using hpNullR x
    exact (sub_eq_zero.mp h).symm
  have hmL (x : A) : m ((1 - e) * x) = m x := by
    simp only [sub_mul, one_mul, map_sub, hmNullL, sub_zero]
  have hmR (x : A) : m (x * (1 - e)) = m x := by
    simp only [mul_sub, mul_one, map_sub, hmNullR, sub_zero]
  refine ⟨hpNull, hmNull, ?_, ?_⟩
  · intro x
    rw [hsplit, hpR, hpL, hmNullR, sub_zero]
  · intro x
    rw [hsplit, hpNullR, hmR, hmL, zero_sub, neg_neg]

end ExpectationGapCompression
