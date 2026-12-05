import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-! Independent finite row and column signs isolate the matching matrix entry
of a bounded map without losing its genuine C⋆-matrix norm budget. -/

open scoped BigOperators Matrix
open CStarMatrix

namespace ExpectationGap.SignedMatrixExtraction

private def sgn (b : Bool) : ℂ := if b then 1 else -1

private theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private def toggle {n : Type*} [DecidableEq n] (i : n) : (n → Bool) ≃ (n → Bool) where
  toFun s := Function.update s i (!s i)
  invFun s := Function.update s i (!s i)
  left_inv s := by
    funext k
    by_cases h : k = i
    · subst k; simp
    · simp [Function.update_of_ne h]
  right_inv s := by
    funext k
    by_cases h : k = i
    · subst k; simp
    · simp [Function.update_of_ne h]

private theorem sum_sign_product {n : Type*} [Fintype n] [DecidableEq n] (i k : n) :
    (∑ s : n → Bool, sgn (s i) * sgn (s k)) =
      if i = k then (Fintype.card (n → Bool) : ℂ) else 0 := by
  by_cases h : i = k
  · subst k
    simp [sgn_sq]
  · simp only [h, ↓reduceIte]
    let g (s : n → Bool) := sgn (s i) * sgn (s k)
    have hg (s : n → Bool) : g (toggle i s) = -g s := by
      simp only [g, toggle, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm h),
        sgn_not, neg_mul]
    have he := Equiv.sum_comp (toggle i) g
    simp only [hg, Finset.sum_neg_distrib] at he
    change (∑ s, g s) = 0
    linear_combination (-1 / 2 : ℂ) * he

section Masks

variable {n A : Type*} [Fintype n] [DecidableEq n] [CStarAlgebra A]

private def rawMask (s : n → Bool) : CStarMatrix n n A :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun i => sgn (s i) • (1 : A))

private theorem rawMask_mul_entry {m : Type*} (s : n → Bool) (X : CStarMatrix n m A) (i : n) (j : m) :
    (rawMask s * X : CStarMatrix n m A) i j = sgn (s i) • X i j := by
  change (Matrix.diagonal (fun k => sgn (s k) • (1 : A)) * CStarMatrix.ofMatrix.symm X) i j = _
  rw [Matrix.diagonal_mul]
  simp

private theorem mul_rawMask_entry {m : Type*} (s : n → Bool) (X : CStarMatrix m n A) (i : m) (j : n) :
    (X * rawMask s : CStarMatrix m n A) i j = sgn (s j) • X i j := by
  change (CStarMatrix.ofMatrix.symm X * Matrix.diagonal (fun k => sgn (s k) • (1 : A))) i j = _
  rw [Matrix.mul_diagonal]
  simp

omit [Fintype n] in
private theorem star_rawMask (s : n → Bool) : star (rawMask (A := A) s) = rawMask s := by
  apply CStarMatrix.ext
  intro i j
  change star ((Matrix.diagonal fun k => sgn (s k) • (1 : A)) j i) =
    (Matrix.diagonal fun k => sgn (s k) • (1 : A)) i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    cases s i <;> simp [sgn]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

private theorem rawMask_sq (s : n → Bool) : rawMask (A := A) s * rawMask s = 1 := by
  apply CStarMatrix.ext
  intro i j
  rw [rawMask_mul_entry, CStarMatrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [rawMask, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply_eq, ite_true,
      smul_smul, sgn_sq, one_smul]
  · simp [rawMask, h]

private def mask (s : n → Bool) : unitary (CStarMatrix n n A) :=
  ⟨rawMask s, ⟨by rw [star_rawMask, rawMask_sq], by rw [star_rawMask, rawMask_sq]⟩⟩

end Masks


section RectangularMultiplication

open scoped WithCStarModule
open WithCStarModule ContinuousLinearMap

variable {m n l A : Type*} [Fintype m] [Fintype n] [Fintype l] [NonUnitalCStarAlgebra A]

omit [Fintype l] in
private theorem toCLM_mul_rect (X : CStarMatrix m n A) (Y : CStarMatrix n l A) :
    toCLM (X * Y : CStarMatrix m l A) = (toCLM Y).comp (toCLM X) := by
  ext v j
  simp only [toCLM_apply_eq_sum, ContinuousLinearMap.comp_apply, equiv_symm_pi_apply,
    CStarMatrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

variable [PartialOrder A] [StarOrderedRing A]

private theorem norm_mul_rect_le (X : CStarMatrix m n A) (Y : CStarMatrix n l A) :
    ‖(X * Y : CStarMatrix m l A)‖ ≤ ‖X‖ * ‖Y‖ := by
  simp only [CStarMatrix.norm_def, toCLM_mul_rect]
  rw [mul_comm]
  exact opNorm_comp_le _ _

end RectangularMultiplication


section Extraction

variable {m n A B : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CStarAlgebra A] [CStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
local notation "Signs" => (m → Bool) × (n → Bool)
local notation "MatA" => CStarMatrix m n A
local notation "MatB" => CStarMatrix m n B

private def entry (i : m) (j : n) : MatA →ₗ[ℂ] A where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [PartialOrder A] [StarOrderedRing A] in
private theorem entry_apply (i : m) (j : n) (X : MatA) : entry i j X = X i j := rfl

/-- Corner injection into a single matrix position. -/
def corner (i : m) (j : n) (x : A) : MatA :=
  ofMatrix (Matrix.single i j x)

private def char (i : m) (j : n) (st : Signs) : ℂ :=
  sgn (st.1 i) * sgn (st.2 j)

private def masked (st : Signs) (X : MatA) : MatA :=
  rawMask st.1 * X * rawMask st.2

omit [PartialOrder A] [StarOrderedRing A] in
private theorem masked_entry (st : Signs) (X : MatA) (i : m) (j : n) :
    masked st X i j = char i j st • X i j := by
  unfold masked char
  rw [mul_rawMask_entry, rawMask_mul_entry, smul_smul, mul_comm]

private theorem chars_sum (i : m) (j : n) (k : m) (l : n) :
    (∑ st : Signs, char i j st * char k l st) =
      if i = k ∧ j = l then (Fintype.card Signs : ℂ) else 0 := by
  calc
    (∑ st : Signs, char i j st * char k l st) =
        (∑ s : m → Bool, sgn (s i) * sgn (s k)) *
        (∑ t : n → Bool, sgn (t j) * sgn (t l)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold char
      ac_rfl
    _ = _ := by
      rw [sum_sign_product, sum_sign_product]
      by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
        simp [h₁, h₂, Fintype.card_prod]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem weighted_mask_sum (X : MatA) (i : m) (j : n) :
    (∑ st : Signs, char i j st • masked st X) =
      (Fintype.card Signs : ℂ) • corner i j (X i j) := by
  apply CStarMatrix.ext
  intro k l
  change entry (A := A) k l (∑ st : Signs, char i j st • masked st X) = _
  simp only [map_sum, map_smul, entry_apply, masked_entry,
    smul_smul, ← Finset.sum_smul, chars_sum, CStarMatrix.smul_apply]
  by_cases h₁ : i = k <;> by_cases h₂ : j = l
  · subst k; subst l
    simp [corner]
  · simp [h₁, h₂, corner]
  · simp [h₁, h₂, corner]
  · simp [h₁, h₂, corner]

/-- The matching entry of T, on the corner inserted at that same position. -/
def entrywiseExtract (T : MatA →L[ℂ] MatB) (X : MatA) : MatB :=
  ofMatrix fun i j => T (corner i j (X i j)) i j

private theorem card_signs_pos : 0 < Fintype.card (Signs : Type _) :=
  Fintype.card_pos_iff.mpr ⟨(fun _ => true, fun _ => true)⟩

/-- Apply independent row and column masks before and after T. -/
noncomputable def signedAvg (T : MatA →L[ℂ] MatB) (X : MatA) : MatB :=
  (Fintype.card Signs : ℂ)⁻¹ • (∑ st : Signs, masked st (T (masked st X)))

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- Independent signs have exactly the desired extraction effect, including
the diagonal. This is separate from simultaneous conjugation by cube roots. -/
theorem signedAvg_eq_extract (T : MatA →L[ℂ] MatB) (X : MatA) :
    signedAvg T X = entrywiseExtract T X := by
  apply CStarMatrix.ext
  intro i j
  change entry (A := B) i j (signedAvg T X) = _
  unfold signedAvg
  simp only [map_smul, map_sum, entry_apply, masked_entry]
  let L : MatA →ₗ[ℂ] B := (entry (A := B) i j).comp T.toLinearMap
  change (Fintype.card Signs : ℂ)⁻¹ • (∑ st : Signs, char i j st • L (masked st X)) = _
  simp only [← map_smul L]
  rw [← map_sum L, weighted_mask_sum, map_smul, smul_smul]
  have hc : (Fintype.card Signs : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_signs_pos (m := m) (n := n)).ne'
  rw [inv_mul_cancel₀ hc, one_smul]
  rfl

private theorem norm_mask_le {k : Type*} [Fintype k] [DecidableEq k] (s : k → Bool) :
    ‖rawMask (A := A) s‖ ≤ 1 := by
  let u : unitary (CStarMatrix k k A) := mask s
  change ‖(u : CStarMatrix k k A)‖ ≤ 1
  rcases subsingleton_or_nontrivial (CStarMatrix k k A) with h | h
  · rw [Subsingleton.elim (u : CStarMatrix k k A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

private theorem norm_masked_le (st : Signs) (X : MatA) : ‖masked st X‖ ≤ ‖X‖ := by
  unfold masked
  apply (norm_mul_rect_le _ _).trans
  have hb : ‖(rawMask st.1 * X : MatA)‖ ≤ ‖X‖ := by
    apply (norm_mul_rect_le _ _).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_mask_le (A := A) st.1) (norm_nonneg X)
  simpa only [mul_one] using
    mul_le_mul hb (norm_mask_le (A := A) st.2) (norm_nonneg _) (norm_nonneg X)

/-- The retained entry maps share the original genuine matrix norm cap.
No positivity of T, normality, or complete boundedness is assumed. -/
theorem norm_entrywiseExtract_le (T : MatA →L[ℂ] MatB) (X : MatA) :
    ‖entrywiseExtract T X‖ ≤ ‖T‖ * ‖X‖ := by
  rw [← signedAvg_eq_extract]
  unfold signedAvg
  rw [norm_smul]
  have hc : (Fintype.card Signs : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_signs_pos (m := m) (n := n)).ne'
  calc
    _ ≤ ‖(Fintype.card Signs : ℂ)⁻¹‖ * (∑ _ : Signs, ‖T‖ * ‖X‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun st _ => ?_)
      exact (norm_masked_le _ _).trans ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_masked_le _ _) (norm_nonneg T)))
    _ = _ := by
      rw [norm_inv, Complex.norm_natCast]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end Extraction


end ExpectationGap.SignedMatrixExtraction
