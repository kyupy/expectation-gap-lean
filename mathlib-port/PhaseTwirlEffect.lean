import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite unitary averaging preserves the effect floor and the norm budget. -/

open scoped BigOperators ComplexOrder
noncomputable section

namespace Candidate2Phase

abbrev Mat (n A : Type*) := CStarMatrix n n A

variable {ι n P N : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
  [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

def phaseTerm (J : Mat n P →⋆ₐ[ℂ] Mat n N)
    (T : Mat n N →L[ℂ] Mat n P) (d : unitary (Mat n P))
    (X : Mat n N) : Mat n P :=
  star (d : Mat n P) *
    T (J (d : Mat n P) * X * star (J (d : Mat n P))) * (d : Mat n P)

def phaseAvg (J : Mat n P →⋆ₐ[ℂ] Mat n N)
    (T : Mat n N →L[ℂ] Mat n P) (D : ι → unitary (Mat n P))
    (w : ι → ℝ) (X : Mat n N) : Mat n P :=
  ∑ i, (w i : ℂ) • phaseTerm J T (D i) X

theorem phaseAvg_effect_and_norm
    (J : Mat n P →⋆ₐ[ℂ] Mat n N) (T : Mat n N →L[ℂ] Mat n P)
    (D : ι → unitary (Mat n P)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (δ : ℝ)
    (hT : ∀ Y : Mat n P, 0 ≤ Y → Y ≤ 1 →
      Y - (δ : ℂ) • (1 : Mat n P) ≤ T (J Y)) :
    (∀ Y : Mat n P, 0 ≤ Y → Y ≤ 1 →
      Y - (δ : ℂ) • (1 : Mat n P) ≤ phaseAvg J T D w (J Y)) ∧
    (∀ X, ‖phaseAvg J T D w X‖ ≤ ‖T‖ * ‖X‖) := by
  classical
  constructor
  · intro Y hY0 hY1
    let L := Y - (δ : ℂ) • (1 : Mat n P)
    have hwC : (∑ i, (w i : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one]
    have hterm (i : ι) : L ≤ phaseTerm J T (D i) (J Y) := by
      let d : Mat n P := D i
      have hd₁ : star d * d = 1 := Unitary.coe_star_mul_self (D i)
      have hd₂ : d * star d = 1 := Unitary.coe_mul_star_self (D i)
      have hy₀ : 0 ≤ d * Y * star d :=
        star_right_conjugate_nonneg hY0 d
      have hy₁ : d * Y * star d ≤ 1 := by
        simpa only [mul_one, hd₂] using
          star_right_conjugate_le_conjugate hY1 d
      have hc : star d * (d * Y * star d) * d = Y := by
        calc
          _ = (star d * d) * Y * (star d * d) := by simp only [mul_assoc]
          _ = Y := by rw [hd₁, one_mul, mul_one]
      have hL :
          star d * (d * Y * star d - (δ : ℂ) • (1 : Mat n P)) * d = L := by
        calc
          _ = star d * (d * Y * star d) * d -
              (δ : ℂ) • (star d * d) := by
            simp only [mul_sub, sub_mul, CStarMatrix.mul_smul,
              CStarMatrix.smul_mul, mul_one]
          _ = L := by rw [hc, hd₁]
      have hb := star_left_conjugate_le_conjugate (hT _ hy₀ hy₁) d
      rw [hL] at hb
      simpa only [phaseTerm, d, map_mul, map_star] using hb
    calc
      L = ∑ i, (w i : ℂ) • L := by
        rw [← Finset.sum_smul, hwC, one_smul]
      _ ≤ phaseAvg J T D w (J Y) := by
        unfold phaseAvg
        exact Finset.sum_le_sum fun i _ =>
          smul_le_smul_of_nonneg_left (hterm i) (Complex.zero_le_real.mpr (hw i))
  · intro X
    let D' (i : ι) : unitary (Mat n N) :=
      ⟨J (D i : Mat n P), Unitary.map_mem J (D i).property⟩
    have hterm (i : ι) : ‖phaseTerm J T (D i) X‖ ≤ ‖T‖ * ‖X‖ := by
      change ‖(star (D i) : Mat n P) *
        T ((D' i : Mat n N) * X * (star (D' i) : Mat n N)) *
        (D i : Mat n P)‖ ≤ _
      simpa only [← Unitary.coe_star, CStarRing.norm_coe_unitary_mul,
        CStarRing.norm_mul_coe_unitary]
        using T.le_opNorm ((D' i : Mat n N) * X * (star (D' i) : Mat n N))
    unfold phaseAvg
    calc
      ‖∑ i, (w i : ℂ) • phaseTerm J T (D i) X‖
          ≤ ∑ i, ‖(w i : ℂ) • phaseTerm J T (D i) X‖ := norm_sum_le _ _
      _ ≤ ∑ i, w i * (‖T‖ * ‖X‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hterm i) (hw i)
      _ = ‖T‖ * ‖X‖ := by rw [← Finset.sum_mul, hw1, one_mul]

end Candidate2Phase
