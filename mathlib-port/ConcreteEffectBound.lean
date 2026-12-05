import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

namespace Candidate2Effects

variable {A P : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]

theorem centered_effect_norm (a : P) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖a + a - 1‖ ≤ 1 := by
  have ha : star a = a := (IsSelfAdjoint.of_nonneg ha0).star_eq
  let b := a + a - 1
  have hb : star b = b := by simp [b, ha]
  have hsq : 0 ≤ b * b := by simpa only [hb] using star_mul_self_nonneg b
  have haSq : a * a ≤ a := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha0
    ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).2 ha1)
  have hdiff : 0 ≤ a - a * a := sub_nonneg.mpr haSq
  have hsum : 0 ≤ (a - a * a) + (a - a * a) := add_nonneg hdiff hdiff
  have hle : b * b ≤ 1 := by
    apply sub_nonneg.mp
    convert add_nonneg hsum hsum using 1
    dsimp [b]
    noncomm_ring
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg (b * b) hsq).2 hle
  rw [← show star b * b = b * b by rw [hb], CStarRing.norm_star_mul_self] at hn
  by_contra! hh
  have hx : ‖b‖ < ‖b‖ * ‖b‖ := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh (zero_lt_one.trans hh)
  exact (not_lt_of_ge hn) (hh.trans hx)

theorem effect_floor_of_defect (S : P →L[ℂ] P) (hS1 : S 1 = 1)
    (hS : ∀ x, IsSelfAdjoint x → IsSelfAdjoint (S x))
    (a : P) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (d : ℝ) (hd : ‖S - ContinuousLinearMap.id ℂ P‖ ≤ d) :
    a - algebraMap ℝ P (d / 2) ≤ S a := by
  let D : P →L[ℂ] P := S - ContinuousLinearMap.id ℂ P
  have hD1 : D 1 = 0 := by simp [D, hS1]
  have htwo : D (a + a - 1) = (2 : ℕ) • D a := by simp only [map_sub, map_add, hD1, sub_zero, two_nsmul]
  have hb : ‖D (a + a - 1)‖ ≤ ‖D‖ := by
    calc
      _ ≤ ‖D‖ * ‖a + a - 1‖ := D.le_opNorm _
      _ ≤ ‖D‖ := mul_le_of_le_one_right (norm_nonneg _) (centered_effect_norm a ha0 ha1)
  rw [htwo, RCLike.norm_nsmul (K := ℂ)] at hb
  rw [two_nsmul, ← two_mul] at hb
  have hhalf : ‖D a‖ ≤ d / 2 := by
    apply (le_div_iff₀ zero_lt_two).2
    rw [mul_comm]
    exact hb.trans hd
  have ha : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha0
  have hx : IsSelfAdjoint (a - S a) := ha.sub (hS a ha)
  have hn : ‖a - S a‖ = ‖D a‖ := by
    change ‖a - S a‖ = ‖S a - a‖
    exact norm_sub_rev _ _
  have hor : a - S a ≤ algebraMap ℝ P (d / 2) :=
    (hx.le_algebraMap_norm_self _).trans (algebraMap_mono P (by rwa [hn]))
  exact (sub_le_comm.mp hor)

end Candidate2Effects
