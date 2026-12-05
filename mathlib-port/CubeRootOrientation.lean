import PhaseTwirlEffect
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel

/-! Oriented cube-root characters and their exact finite averaging
orthogonality. A simultaneous conjugation keeps the ordered off-diagonal
position, unlike independent sign averages. -/

open Set
open scoped Classical BigOperators Matrix
open CStarMatrix

namespace ExpectationGap.CubeRootOrientation

noncomputable section

private def ω : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

private theorem omega_pow_eq_one_iff (m : ℕ) : ω ^ m = 1 ↔ 3 ∣ m := by
  rw [ω, ← Complex.exp_nat_mul]
  have he : (m : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (3 : ℕ) := by
    push_cast
    ring
  rw [he]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide : (3 : ℕ) ≠ 0)

private theorem omega_pow_three : ω ^ 3 = 1 := (omega_pow_eq_one_iff 3).mpr dvd_rfl

private def baseChar : AddChar (ZMod 3) ℂ where
  toFun a := ω ^ a.val
  map_zero_eq_one' := by simp only [ZMod.val_zero, pow_zero]
  map_add_eq_mul' x y := by simp only [ZMod.val_add, ← pow_eq_pow_mod _ omega_pow_three, ← pow_add]

private theorem baseChar_eq_one (a : ZMod 3) : baseChar a = 1 ↔ a = 0 := by
  change ω ^ a.val = 1 ↔ a = 0
  rw [omega_pow_eq_one_iff]
  refine ⟨fun h => (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt a)), ?_⟩
  rintro rfl
  simp

private theorem norm_baseChar (a : ZMod 3) : ‖baseChar a‖ = 1 := by
  change ‖ω ^ a.val‖ = 1
  rw [norm_pow, ω, Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem star_baseChar (a : ZMod 3) : star (baseChar a) = baseChar (-a) := by
  have h₁ : star (baseChar a) * baseChar a = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_baseChar]
    simp
  have h₂ : baseChar (-a) * baseChar a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hn : baseChar a ≠ 0 := by
    intro ha
    have he := norm_baseChar a
    rw [ha, norm_zero] at he
    exact zero_ne_one he
  exact mul_right_cancel₀ hn (h₁.trans h₂.symm)

/-- Additive weight of a matrix position under diagonal conjugation. -/
def grade {n : Type*} (i j : n) : (n → ZMod 3) →+ ZMod 3 where
  toFun s := s i - s j
  map_zero' := by simp
  map_add' _ _ := by simp only [Pi.add_apply]; abel

@[simp]
theorem grade_apply {n : Type*} (i j : n) (s : n → ZMod 3) :
    grade i j s = s i - s j := rfl

/-- An oriented off-diagonal grade can agree only with the identical ordered
position (not with its reverse, and never with a diagonal). -/
theorem grade_eq_iff_of_offDiagonal {n : Type*} (i j k l : n) (hij : i ≠ j) :
    grade i j = grade k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have hI := DFunLike.congr_fun h (Pi.single i (1 : ZMod 3))
    have hJ := DFunLike.congr_fun h (Pi.single j (1 : ZMod 3))
    have hik : i = k := by
      by_contra hn
      by_cases hil : i = l
      · subst l
        have bad : (1 : ZMod 3) = -1 := by simpa [Pi.single, hij, hn, Ne.symm hij, Ne.symm hn] using hI
        exact (by decide : (1 : ZMod 3) ≠ -1) bad
      · simp [Pi.single, Ne.symm hij, Ne.symm hn, Ne.symm hil] at hI
    subst k
    refine ⟨rfl, ?_⟩
    by_contra hjl
    simp [Pi.single, hij, Ne.symm hjl] at hJ
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Exact character orthogonality of the finite product of ternary phases. -/
theorem sum_orientation_weights {n : Type*} [Fintype n] [DecidableEq n] (i j k l : n) :
    (∑ s : (n → ZMod 3), baseChar (grade k l s - grade i j s)) =
      if grade i j = grade k l then (Fintype.card (n → ZMod 3) : ℂ) else 0 := by
  classical
  by_cases h : grade i j = grade k l
  · simp [h, AddChar.map_zero_eq_one]
  · simp only [h, ↓reduceIte]
    let χ := baseChar.compAddMonoidHom (grade k l - grade i j)
    have hc : χ ≠ 0 := by
      intro hf
      apply h
      apply AddMonoidHom.ext
      intro s
      have hs : χ s = 1 := DFunLike.congr_fun hf s
      have hz : grade k l s - grade i j s = 0 := (baseChar_eq_one _).mp hs
      exact (sub_eq_zero.mp hz).symm
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hc


section Twirl

variable {n A B : Type*} [Fintype n] [DecidableEq n]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
local notation "MatA" => CStarMatrix n n A
local notation "MatB" => CStarMatrix n n B
local notation "Phases" => (n → ZMod 3)

private def rawMask (s : Phases) : MatA :=
  ofMatrix (Matrix.diagonal fun i => baseChar (s i) • (1 : A))

omit [Fintype n] [PartialOrder A] [StarOrderedRing A] in
private theorem star_rawMask (s : Phases) : star (rawMask (A := A) s) = rawMask (-s) := by
  apply CStarMatrix.ext
  intro i j
  change star ((Matrix.diagonal fun k => baseChar (s k) • (1 : A)) j i) =
    (Matrix.diagonal fun k => baseChar ((-s) k) • (1 : A)) i j
  by_cases h : i = j
  · subst j
    simp [star_smul, star_baseChar]
  · simp [h, Ne.symm h]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem rawMask_add (s t : Phases) :
    rawMask (A := A) s * rawMask t = rawMask (s + t) := by
  change ofMatrix (Matrix.diagonal (fun i => baseChar (s i) • (1 : A)) *
    Matrix.diagonal (fun i => baseChar (t i) • (1 : A))) = _
  change (Matrix.diagonal (fun i => baseChar (s i) • (1 : A)) *
    Matrix.diagonal (fun i => baseChar (t i) • (1 : A))) =
    (Matrix.diagonal fun i => baseChar ((s + t) i) • (1 : A))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp [smul_smul, AddChar.map_add_eq_mul, mul_comm]

omit [Fintype n] [PartialOrder A] [StarOrderedRing A] in
private theorem rawMask_zero : rawMask (A := A) (0 : Phases) = 1 := by
  have he : (fun i : n => baseChar ((0 : Phases) i) • (1 : A)) = fun _ => 1 := by
    funext i
    simp
  unfold rawMask
  rw [he]
  rfl

/-- The actual diagonal unitary with independent cube-root phases. -/
def phaseMask (s : Phases) : unitary MatA :=
  ⟨rawMask s, ⟨by rw [star_rawMask, rawMask_add, neg_add_cancel, rawMask_zero],
    by rw [star_rawMask, rawMask_add, add_neg_cancel, rawMask_zero]⟩⟩

private def conjBy (s : Phases) (X : MatA) : MatA :=
  rawMask s * X * rawMask (-s)

omit [PartialOrder A] [StarOrderedRing A] in
private theorem conjBy_apply (s : Phases) (X : MatA) (i j : n) :
    conjBy s X i j = baseChar (grade i j s) • X i j := by
  change (Matrix.diagonal (fun k => baseChar (s k) • (1 : A)) * ofMatrix.symm X *
    Matrix.diagonal (fun k => baseChar ((-s) k) • (1 : A))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [grade_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, smul_smul, mul_comm]

private def atEntry (i j : n) : MatA →ₗ[ℂ] A where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [PartialOrder A] [StarOrderedRing A] in
private theorem atEntry_apply (i j : n) (X : MatA) : atEntry i j X = X i j := rfl

/-- Keep only entries with the same character as the specified position.
This keeps a single entry off the diagonal, but all diagonal entries on it. -/
def sameGradePart (i j : n) (X : MatA) : MatA :=
  ofMatrix fun k l => if grade i j = grade k l then X k l else 0

omit [Fintype n] [PartialOrder A] [StarOrderedRing A] in
theorem sameGradePart_offDiagonal (i j : n) (hij : i ≠ j) (X : MatA) :
    sameGradePart i j X = ofMatrix (Matrix.single i j (X i j)) := by
  apply CStarMatrix.ext
  intro k l
  change (if grade i j = grade k l then X k l else 0) =
    (if i = k ∧ j = l then X i j else 0)
  rw [grade_eq_iff_of_offDiagonal i j k l hij]
  split_ifs with h
  · rw [← h.1, ← h.2]
  · rfl

omit [PartialOrder A] [StarOrderedRing A] in
set_option maxHeartbeats 1000000 in
private theorem weighted_conj_sum (X : MatA) (i j : n) :
    (∑ s : Phases, baseChar (- grade i j s) • conjBy s X) =
      (Fintype.card Phases : ℂ) • sameGradePart i j X := by
  apply CStarMatrix.ext
  intro k l
  change atEntry (A := A) k l (∑ s : Phases, baseChar (- grade i j s) • conjBy s X) = _
  simp only [map_sum, map_smul, atEntry_apply, conjBy_apply, smul_smul]
  have hf (s : Phases) : baseChar (-grade i j s) * baseChar (grade k l s) =
      baseChar (grade k l s - grade i j s) := by
    rw [← AddChar.map_add_eq_mul, add_comm, ← sub_eq_add_neg]
  simp only [hf, ← Finset.sum_smul, CStarMatrix.smul_apply]
  change (∑ s : Phases, baseChar (grade k l s - grade i j s)) • X k l = _
  calc
    _ = (if grade i j = grade k l then (Fintype.card Phases : ℂ) else 0) • X k l :=
      congrArg (fun z : ℂ => z • X k l) (sum_orientation_weights i j k l)
    _ = _ := by
      change _ = (Fintype.card Phases : ℂ) • (if grade i j = grade k l then X k l else 0)
      by_cases h : grade i j = grade k l <;> simp [h]

private theorem phases_card_ne_zero : (Fintype.card (Phases : Type _) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩).ne'

/-- The concrete independently chosen diagonal phase average takes its value
at (i,j) from precisely the same-character input entries. -/
noncomputable def phaseTwirl (T : MatA →L[ℂ] MatB) (X : MatA) : MatB :=
  (Fintype.card Phases : ℂ)⁻¹ • (∑ s : Phases, conjBy (-s) (T (conjBy s X)))

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem phaseTwirl_entry (T : MatA →L[ℂ] MatB) (X : MatA) (i j : n) :
    phaseTwirl T X i j = T (sameGradePart i j X) i j := by
  change atEntry (A := B) i j (phaseTwirl T X) = _
  unfold phaseTwirl
  simp only [map_smul, map_sum, atEntry_apply, conjBy_apply]
  have he (s : Phases) : grade i j (-s) = -grade i j s := map_neg _ _
  simp only [he]
  let L : MatA →ₗ[ℂ] B := (atEntry (A := B) i j).comp T.toLinearMap
  change (Fintype.card Phases : ℂ)⁻¹ • (∑ s : Phases, baseChar (- grade i j s) • L (conjBy s X)) = _
  simp only [← map_smul L]
  rw [← map_sum L, weighted_conj_sum, map_smul, smul_smul, inv_mul_cancel₀ phases_card_ne_zero, one_smul]
  rfl

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- Cube-root twirling retains exactly the oriented off-diagonal entry map. -/
theorem phaseTwirl_offDiagonal (T : MatA →L[ℂ] MatB) (X : MatA) (i j : n) (hij : i ≠ j) :
    phaseTwirl T X i j = T (ofMatrix (Matrix.single i j (X i j))) i j := by
  rw [phaseTwirl_entry, sameGradePart_offDiagonal _ _ hij]

open Candidate2Phase

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
private theorem phaseAvg_by_masks (J : MatB →⋆ₐ[ℂ] MatA) (T : MatA →L[ℂ] MatB)
    (hJ : ∀ s : Phases, J (rawMask (A := B) s) = rawMask (A := A) s) (X : MatA) :
    phaseAvg J T (fun s : Phases => phaseMask (A := B) s)
        (fun _ => (Fintype.card Phases : ℝ)⁻¹) X = phaseTwirl T X := by
  have hterm (s : Phases) : phaseTerm J T (phaseMask (A := B) s) X =
      conjBy (-s) (T (conjBy s X)) := by
    change star (rawMask s) * T (J (rawMask s) * X * star (J (rawMask s))) * rawMask s = _
    rw [hJ, star_rawMask, star_rawMask]
    simp only [conjBy, neg_neg]
  simp only [phaseAvg, phaseTwirl, hterm, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.smul_sum]

/-- The actual oriented cube-root twirl preserves the original effect
floor and genuine matrix norm cap, as a finite unitary average. -/
theorem phaseTwirl_effect_and_norm (J : MatB →⋆ₐ[ℂ] MatA) (T : MatA →L[ℂ] MatB)
    (hJ : ∀ s : Phases, J ((phaseMask (A := B) s : unitary MatB) : MatB) =
      ((phaseMask (A := A) s : unitary MatA) : MatA))
    (δ : ℝ) (hT : ∀ Y : MatB, 0 ≤ Y → Y ≤ 1 →
      Y - (δ : ℂ) • (1 : MatB) ≤ T (J Y)) :
    (∀ Y : MatB, 0 ≤ Y → Y ≤ 1 →
      Y - (δ : ℂ) • (1 : MatB) ≤ phaseTwirl T (J Y)) ∧
    (∀ X, ‖phaseTwirl T X‖ ≤ ‖T‖ * ‖X‖) := by
  let w : Phases → ℝ := fun _ => (Fintype.card Phases : ℝ)⁻¹
  have hcard : (Fintype.card Phases : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩).ne'
  have hw : ∀ s, 0 ≤ w s := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw1 : ∑ s, w s = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have h := phaseAvg_effect_and_norm J T (fun s : Phases => phaseMask (A := B) s) w hw hw1 δ hT
  have hraw : ∀ s : Phases, J (rawMask (A := B) s) = rawMask (A := A) s := hJ
  simpa only [w, phaseAvg_by_masks J T hraw] using h

end Twirl

end

end ExpectationGap.CubeRootOrientation
