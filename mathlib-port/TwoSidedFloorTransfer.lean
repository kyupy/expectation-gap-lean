import ColumnRectangularBound
import HermitianSymmetrization
import TriangularSelection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The matrix lower floor under two-sided finite-column averaging

Paired finite averages are genuine Hilbert-space compressions at larger
matrix levels. They alone preserve the lower floor. An iterated WOT limit
of left and right averages is compared to paired averages by finite
triangular selection with one common filter and a normalized concatenation.
-/

open Filter
open scoped Topology BigOperators Matrix InnerProductSpace CStarAlgebra

namespace ExpectationGap.TwoSidedFloor
open ColumnOrbit ColumnAveraging ColumnRectangularBound RectangularObservation
open Candidate2Hermitian

noncomputable section

section Algebra

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]

/-- The left-column counterpart of the right average used for modularity. -/
def leftAverage (j : P →⋆ₐ[ℂ] A) (a : RightColumn P) (T : A →L[ℂ] P) : A →L[ℂ] P :=
  ∑ i : a.Index, (ContinuousLinearMap.mul ℂ P (star (a.entry i))).comp
    (T.comp (ContinuousLinearMap.mul ℂ A (j (a.entry i))))

@[simp] theorem leftAverage_apply
    (j : P →⋆ₐ[ℂ] A) (a : RightColumn P) (T : A →L[ℂ] P) (x : A) :
    leftAverage j a T x = ∑ i : a.Index, star (a.entry i) * T (j (a.entry i) * x) := by
  simp [leftAverage]

/-- The left action is obtained by star-conjugating the right action. -/
theorem leftAverage_eq_starConjugate (j : P →⋆ₐ[ℂ] A) (a : RightColumn P)
    (T : A →L[ℂ] P) :
    leftAverage j a T = starConjugate (rightAverage j a.entry (starConjugate T)) := by
  ext x
  simp only [leftAverage_apply, starConjugate_apply, rightAverage_apply, star_sum, star_mul,
    ← map_star, star_star]

/-- Use distinct columns on the left and right before selecting one paired column. -/
def pairedAverage (j : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (T : A →L[ℂ] P) : A →L[ℂ] P :=
  leftAverage j a (rightAverage j b.entry T)

theorem pairedAverage_apply
    (j : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (T : A →L[ℂ] P) (x : A) :
    pairedAverage j a b T x =
      ∑ i : a.Index, ∑ k : b.Index,
        star (a.entry i) * T (j (a.entry i) * x * j (star (b.entry k))) * b.entry k := by
  simp only [pairedAverage, leftAverage_apply, rightAverage_apply, Finset.mul_sum, mul_assoc]

/-- Interchanging the columns adjoints the result on selfadjoint tests. -/
theorem pairedAverage_star
    (j : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (T : A →L[ℂ] P)
    (hT : ∀ x, T (star x) = star (T x)) (x : A) :
    star (pairedAverage j a b T x) = pairedAverage j b a T (star x) := by
  simp only [pairedAverage_apply, star_sum, star_mul, ← hT, ← map_star, star_star, mul_assoc]
  exact Finset.sum_comm

/-- Uniform normalization of m concatenated columns. -/
def concatScale (m : ℕ) : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℝ)

private theorem star_concatScale (m : ℕ) : star (concatScale m) = concatScale m := by
  simp [concatScale]

private theorem concatScale_sq (m : ℕ) :
    concatScale m * concatScale m = (m : ℂ)⁻¹ := by
  unfold concatScale
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Stack arbitrary finite lengths; no padding or common length is needed. -/
def concatColumn {m : ℕ} (hm : 0 < m) (a : Fin m → RightColumn P) : RightColumn P where
  Index := Σ i : Fin m, (a i).Index
  finite := inferInstance
  entry ij := concatScale m • (a ij.1).entry ij.2
  normalized := by
    simp only [Fintype.sum_sigma, star_smul, star_concatScale, smul_mul_assoc, mul_smul_comm, smul_smul,
      concatScale_sq, ← Finset.smul_sum, RightColumn.normalized, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      one_smul]

@[simp] theorem concatColumn_entry {m : ℕ} (hm : 0 < m) (a : Fin m → RightColumn P)
    (ij : Σ i : Fin m, (a i).Index) :
    (concatColumn hm a).entry ij = concatScale m • (a ij.1).entry ij.2 := rfl

private theorem scaled_pair_term (m : ℕ) (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P)
    (a b : P) (x : A) :
    star (concatScale m • a) *
        T (j (concatScale m • a) * x * j (star (concatScale m • b))) *
        (concatScale m • b) =
      ((m : ℂ) ^ 2)⁻¹ • (star a * T (j a * x * j (star b)) * b) := by
  simp only [star_smul, star_concatScale, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  calc
    _ = (concatScale m * concatScale m) ^ 2 := by ring
    _ = _ := by rw [concatScale_sq, inv_pow]

/-- Exactly the normalized double sum of all mixed pairs, including the diagonal. -/
theorem pairedAverage_concat {m : ℕ} (hm : 0 < m) (a : Fin m → RightColumn P)
    (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) (x : A) :
    pairedAverage j (concatColumn hm a) (concatColumn hm a) T x =
      ((m : ℂ) ^ 2)⁻¹ • ∑ i : Fin m, ∑ k : Fin m, pairedAverage j (a i) (a k) T x := by
  rw [pairedAverage_apply]
  change (∑ a' : Σ i : Fin m, (a i).Index, ∑ b' : Σ k : Fin m, (a k).Index,
    star (concatScale m • (a a'.1).entry a'.2) *
      T (j (concatScale m • (a a'.1).entry a'.2) * x *
        j (star (concatScale m • (a b'.1).entry b'.2))) *
      (concatScale m • (a b'.1).entry b'.2)) = _
  simp only [Fintype.sum_sigma, scaled_pair_term, ← Finset.smul_sum, pairedAverage_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

end Algebra

section HilbertBlocks

variable {P A H : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The actual block operator on the finite Hilbert ℓ² sums. -/
def matrixOp (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n P) :
    (PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : m => H) :=
  rectangle fun i j => ρ (X i j)

/-- Apply a bounded complex-linear map entrywise, then represent the result. -/
def amplify (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : A →L[ℂ] P) (X : Matrix m n A) :
    (PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : m => H) :=
  matrixOp ρ (X.map T)

theorem matrixOp_conjTranspose (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n P) :
    matrixOp ρ X.conjTranspose = (matrixOp ρ X).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [matrixOp, PiLp.inner_apply, rectangle_apply, Matrix.conjTranspose_apply,
    map_star, ContinuousLinearMap.star_eq_adjoint, sum_inner, inner_sum,
    ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

theorem amplify_adjoint (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : A →L[ℂ] P) (X : Matrix m n A) :
    (amplify ρ T X).adjoint = amplify ρ (starConjugate T) X.conjTranspose := by
  unfold amplify
  rw [← matrixOp_conjTranspose]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starConjugate_apply, star_star]

omit [Fintype m] in
/-- On a faithful representation every entry can be recovered by testing one column. -/
theorem matrixOp_injective (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hρ : Function.Injective ρ) :
    Function.Injective (matrixOp (m := m) (n := n) ρ) := by
  classical
  intro X Y h
  ext i j
  apply hρ
  apply ContinuousLinearMap.ext
  intro x
  let u : PiLp 2 fun _ : n => H := WithLp.toLp 2 (Pi.single j x)
  have he := congrArg (fun M : (PiLp 2 fun _ : n => H) →L[ℂ]
    (PiLp 2 fun _ : m => H) => M u i) h
  simpa [matrixOp, u, Pi.single_apply, apply_ite] using he

/-- The enlarged block stores D(aᵢ) X D(bⱼ*) in entry (i,j). -/
def inflatedBlock (w : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (X : Matrix m n A) :
    Matrix (a.Index × m) (b.Index × n) A :=
  fun ik jl => w (a.entry ik.1) * X ik.2 jl.2 * w (star (b.entry jl.1))

omit [Fintype m] in
/-- The enlarged input is the original block between the two concrete Hilbert columns. -/
theorem matrixOp_inflatedBlock (σ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (w : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (X : Matrix m n A) :
    matrixOp σ (inflatedBlock w a b X) =
      (diagonalColumn (fun i => σ (w (a.entry i)))).comp
        ((matrixOp σ X).comp (diagonalRow fun k => σ (w (b.entry k)))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply (WithLp.ext_iff 2).mpr
  funext i
  simp only [matrixOp, rectangle_apply, ContinuousLinearMap.comp_apply, diagonalColumn_apply,
    diagonalRow_apply, inflatedBlock, Fintype.sum_prod_type_right, map_mul, map_star,
    mul_apply_eq_comp, map_sum]

omit [Fintype m] in
/-- The averaged output is exactly the amplified enlarged test compressed
on each side by the two represented columns. -/
theorem amplify_pairedAverage (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (j : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (T : A →L[ℂ] P) (X : Matrix m n A) :
    amplify ρ (pairedAverage j a b T) X =
      (diagonalRow (fun i => ρ (a.entry i))).comp
        ((amplify ρ T (inflatedBlock j a b X)).comp (diagonalColumn fun k => ρ (b.entry k))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply (WithLp.ext_iff 2).mpr
  funext i
  simp only [amplify, matrixOp, rectangle_apply, ContinuousLinearMap.comp_apply,
    diagonalRow_apply, diagonalColumn_apply, inflatedBlock, Fintype.sum_prod_type_right,
    Matrix.map_apply, pairedAverage_apply, map_sum, map_mul, map_star, sum_apply,
    mul_apply_eq_comp]
  exact Finset.sum_comm

omit [Fintype m] [Fintype n] in
/-- Introduction of the inclusion commutes with making the enlarged block. -/
theorem inflatedBlock_map (j : P →⋆ₐ[ℂ] A) (a b : RightColumn P) (X : Matrix m n P) :
    inflatedBlock j a b (X.map j) = (inflatedBlock (StarAlgHom.id ℂ P) a b X).map j := by
  ext i k
  simp only [inflatedBlock, Matrix.map_apply, map_mul, StarAlgHom.coe_id, id_eq]

end HilbertBlocks

section Bounds

variable {P A G H : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complete rectangular norm cap in the actual spatial representations. -/
def RectangularCap (σ : A →⋆ₐ[ℂ] (G →L[ℂ] G)) (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : A →L[ℂ] P) (C : ℝ) : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (X : Matrix m n A),
    ‖amplify ρ T X‖ ≤ C * ‖matrixOp σ X‖

/-- The effect floor for every finite matrix over the included algebra. -/
def MatrixFloor (j : P →⋆ₐ[ℂ] A) (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : A →L[ℂ] P) (δ : ℝ) : Prop :=
  ∀ (n : Type) [Fintype n] (X : Matrix n n P), 0 ≤ matrixOp ρ X → matrixOp ρ X ≤ 1 →
    matrixOp ρ X - (δ : ℂ) • 1 ≤ amplify ρ T (X.map j)

private theorem contractive_sandwich {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : G →L[ℂ] H) (T : F →L[ℂ] G) (R : E →L[ℂ] F)
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) : ‖L.comp (T.comp R)‖ ≤ ‖T‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ 1 * ‖T.comp R‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖T.comp R‖ := one_mul _
    _ ≤ ‖T‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hR

set_option maxHeartbeats 800000 in
/-- The mixed pairs, including the diagonal, have the same complete norm cap. -/
theorem RectangularCap.paired
    {σ : A →⋆ₐ[ℂ] (G →L[ℂ] G)} {ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {T : A →L[ℂ] P} {C : ℝ} (hT : RectangularCap σ ρ T C) (hC : 0 ≤ C)
    (j : P →⋆ₐ[ℂ] A) (a b : RightColumn P) : RectangularCap σ ρ (pairedAverage j a b T) C := by
  intro m n _ _ X
  let Y := inflatedBlock j a b X
  have hL : ‖diagonalRow (n := m) (fun i : a.Index => ρ (a.entry i))‖ ≤ 1 :=
    norm_diagonalRow_le_one _ (normalized_map ρ a)
  have hR : ‖diagonalColumn (n := n) (fun k : b.Index => ρ (b.entry k))‖ ≤ 1 :=
    norm_diagonalColumn_le_one _ (normalized_map ρ b)
  have hL' : ‖diagonalColumn (n := m) (fun i : a.Index => σ (j (a.entry i)))‖ ≤ 1 :=
    norm_diagonalColumn_le_one _ (normalized_map (σ.comp j) a)
  have hR' : ‖diagonalRow (n := n) (fun k : b.Index => σ (j (b.entry k)))‖ ≤ 1 :=
    norm_diagonalRow_le_one _ (normalized_map (σ.comp j) b)
  have hX : ‖matrixOp σ Y‖ ≤ ‖matrixOp σ X‖ := by
    dsimp only [Y]
    rw [matrixOp_inflatedBlock]
    exact contractive_sandwich _ _ _ hL' hR'
  calc
    ‖amplify ρ (pairedAverage j a b T) X‖ ≤ ‖amplify ρ T Y‖ := by
      rw [amplify_pairedAverage]
      exact contractive_sandwich _ _ _ hL hR
    _ ≤ C * ‖matrixOp σ Y‖ := hT (a.Index × m) (b.Index × n) Y
    _ ≤ C * ‖matrixOp σ X‖ := mul_le_mul_of_nonneg_left hX hC

end Bounds

section Compression

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open ContinuousLinearMap

private theorem adjoint_sandwich_mono (S : F →L[ℂ] E) :
    Monotone (fun Y : E →L[ℂ] E => S.adjoint.comp (Y.comp S)) := by
  intro X Y h
  rw [ContinuousLinearMap.le_def] at h ⊢
  simpa only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp] using h.adjoint_conj S

private theorem comp_adjoint_le_one_of_gram (D : E →L[ℂ] F) (hD : D.adjoint.comp D = 1) :
    D.comp D.adjoint ≤ 1 := by
  have hP : IsStarProjection (D.comp D.adjoint) := by
    rw [isStarProjection_iff']
    constructor
    · change (D.comp D.adjoint).comp (D.comp D.adjoint) = D.comp D.adjoint
      calc
        _ = D.comp ((D.adjoint.comp D).comp D.adjoint) := by simp only [comp_assoc]
        _ = _ := by rw [hD, one_def, id_comp]
    · rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  exact sub_nonneg.mp hP.one_sub.nonneg

private theorem adjoint_sandwich_cancel (D : E →L[ℂ] F) (hD : D.adjoint.comp D = 1)
    (X : E →L[ℂ] E) :
    D.adjoint.comp ((D.comp (X.comp D.adjoint)).comp D) = X := by
  calc
    _ = (D.adjoint.comp D).comp (X.comp (D.adjoint.comp D)) := by simp only [comp_assoc]
    _ = _ := by rw [hD, one_def, id_comp, comp_id]

end Compression

section Floor

variable {P A H : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open ContinuousLinearMap

/-- A paired finite normalized column preserves the full matrix lower floor.
The inflated input is an effect, and the two occurrences of D*D are exactly 1. -/
theorem MatrixFloor.paired_same {j : P →⋆ₐ[ℂ] A} {ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {T : A →L[ℂ] P} {δ : ℝ} (hT : MatrixFloor j ρ T δ) (a : RightColumn P) :
    MatrixFloor j ρ (pairedAverage j a a T) δ := by
  intro n _ X hX0 hX1
  let D := diagonalColumn (n := n) fun i => ρ (a.entry i)
  let Y := inflatedBlock (StarAlgHom.id ℂ P) a a X
  have hGram : D.adjoint.comp D = 1 := by
    rw [← diagonalRow_eq_adjoint]
    exact diagonalRow_comp_diagonalColumn _ (normalized_map ρ a)
  have hY : matrixOp ρ Y = D.comp ((matrixOp ρ X).comp D.adjoint) := by
    simpa only [diagonalRow_eq_adjoint, StarAlgHom.coe_id, id_eq] using
      matrixOp_inflatedBlock ρ (StarAlgHom.id ℂ P) a a X
  have hY0 : 0 ≤ matrixOp ρ Y := by
    rw [hY, nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hX0).conj_adjoint D
  have hY1 : matrixOp ρ Y ≤ 1 := by
    have hh := adjoint_sandwich_mono D.adjoint hX1
    change D.adjoint.adjoint.comp ((matrixOp ρ X).comp D.adjoint) ≤
      D.adjoint.adjoint.comp ((1 : _ →L[ℂ] _).comp D.adjoint) at hh
    rw [adjoint_adjoint, one_def, id_comp, ← hY] at hh
    exact hh.trans (comp_adjoint_le_one_of_gram D hGram)
  have hb := adjoint_sandwich_mono D (hT _ Y hY0 hY1)
  change D.adjoint.comp ((matrixOp ρ Y - (δ : ℂ) • 1).comp D) ≤
    D.adjoint.comp ((amplify ρ T (Y.map j)).comp D) at hb
  rw [sub_comp, smul_comp, comp_sub, comp_smul, one_def, id_comp, hGram, hY,
    adjoint_sandwich_cancel D hGram] at hb
  rw [amplify_pairedAverage, inflatedBlock_map, diagonalRow_eq_adjoint]
  exact hb

end Floor

section TriangularMean

/-- The scalar normalized mean of the whole square of pairs. -/
def pairMean {B : Type*} {m : ℕ} (v : B → B → ℝ) (f : Fin m → B) : ℝ :=
  (∑ i : Fin m, ∑ k : Fin m, v (f i) (f k)) / (m : ℝ) ^ 2

/-- The uniform diagonal budget is paid only m times, not m² times. -/
theorem pairMean_le {B : Type*} {m : ℕ} (hm : 0 < m)
    (v : B → B → ℝ) (f : Fin m → B) (z ε D : ℝ) (hε : 0 ≤ ε)
    (hsym : ∀ b c, v b c = v c b) (hdiag : ∀ b, v b b ≤ z + D)
    (htri : ∀ i k, i < k → v (f i) (f k) ≤ z + ε) :
    pairMean v f ≤ z + ε + D / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let w (i k : Fin m) : ℝ := (z + ε) + if i = k then D else 0
  have hpoint (i k : Fin m) : v (f i) (f k) ≤ w i k := by
    rcases lt_trichotomy i k with h | rfl | h
    · simpa only [w, ite_eq_right h.ne, add_zero] using htri i k h
    · dsimp only [w]
      rw [ite_eq_left (rfl : i = i)]
      linarith [hdiag (f i)]
    · rw [hsym (f i) (f k)]
      simpa only [w, ite_eq_right h.ne', add_zero] using htri k i h
  have hw : (∑ i : Fin m, ∑ k : Fin m, w i k) =
      (m : ℝ)^2 * (z + ε) + (m : ℝ) * D := by
    simp [w, Finset.sum_add_distrib]
    ring
  calc
    pairMean v f ≤ (∑ i : Fin m, ∑ k : Fin m, w i k) / (m : ℝ)^2 :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpoint i k) (sq_nonneg _)
    _ = _ := by rw [hw]; field_simp

/-- A real scalar lower bound shared by all normalized paired averages
survives the two successive limits, even without convergence as a double net. -/
theorem le_of_triangular_averages {B : Type*} (L : Filter B) [L.NeBot]
    (v : B → B → ℝ) (middle : B → ℝ) (target floor : ℝ)
    (hInner : ∀ b, Tendsto (v b) L (𝓝 (middle b)))
    (hOuter : Tendsto middle L (𝓝 target))
    (hsym : ∀ b c, v b c = v c b) (hdiag : ∃ M, ∀ b, v b b ≤ M)
    (hFloor : ∀ (m : ℕ), 0 < m → ∀ f : Fin m → B, floor ≤ pairMean v f) :
    floor ≤ target := by
  obtain ⟨M, hM⟩ := hdiag
  let D := max 0 (M - target)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (D / (ε / 2)))
  have hmR : 0 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmp : 0 < m := Nat.cast_pos.mp hmR
  have hD : D / (m : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hmR).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε').mp ((le_max_right _ _).trans_lt hm)
  have htail : ∀ᶠ b in L, middle b < target + ε / 2 :=
    (tendsto_order.mp hOuter).2 _ (lt_add_of_pos_right _ hε')
  obtain ⟨f, hf⟩ : ∃ f : Fin m → B, Candidate2Triangular.Good
    (fun b => middle b < target + ε / 2) (fun b c => v b c < target + ε / 2) f := by
    apply Candidate2Triangular.select
    intro k g hg
    have hpair : ∀ᶠ b in L, ∀ i : Fin k, v (g i) b < target + ε / 2 :=
      eventually_all.2 fun i => (tendsto_order.mp (hInner (g i))).2 _ (hg.1 i)
    exact (htail.and hpair).exists
  have hbound := pairMean_le hmp v f target (ε / 2) D hε'.le hsym
    (fun b => (hM b).trans (by linarith [le_max_right 0 (M - target)]))
    (fun i k hik => (hf.2 i k hik).le)
  linarith [hFloor m hmp f]

end TriangularMean

section Observations

variable {P A H B : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- Finite amplification at a fixed block is complex-linear in the map. -/
def amplifyLinear (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n A) :
    (A →L[ℂ] P) →ₗ[ℂ] ((PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : m => H)) where
  toFun T := amplify ρ T X
  map_add' T S := by
    apply ContinuousLinearMap.ext
    intro u
    apply (WithLp.ext_iff 2).mpr
    funext i
    simp [amplify, matrixOp, Finset.sum_add_distrib]
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro u
    apply (WithLp.ext_iff 2).mpr
    funext i
    simp [amplify, matrixOp, Finset.smul_sum]

@[simp] theorem amplifyLinear_apply (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n A)
    (T : A →L[ℂ] P) : amplifyLinear ρ X T = amplify ρ T X := rfl

/-- The weak limit of fixed-left-column averages is the corresponding
left average of the pointwise weak limit. -/
theorem tendsto_leftAverage {L : Filter B} (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (j : P →⋆ₐ[ℂ] A)
    (a : RightColumn P) {T : B → A →L[ℂ] P} {S : A →L[ℂ] P}
    (hT : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (T b x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (S x))))) (x : A) :
    Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (leftAverage j a (T b) x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (leftAverage j a S x)))) := by
  apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
  intro u v
  simp only [leftAverage_apply, map_sum, map_mul, map_star, ContinuousLinearMapWOT.ofCLM_apply,
    sum_apply, mul_apply_eq_comp, inner_sum, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact tendsto_finsetSum _ fun i _ =>
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
      (hT (j (a.entry i) * x))) u (ρ (a.entry i) v)

/-- Conjugating both star operations respects pointwise WOT. -/
theorem tendsto_starConjugate {L : Filter B} (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    {T : B → A →L[ℂ] P} {S : A →L[ℂ] P}
    (hT : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (T b x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (S x))))) (x : A) :
    Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (starConjugate (T b) x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (starConjugate S x)))) := by
  have hstar (U : H →L[ℂ] H) :
      star (ContinuousLinearMapWOT.ofCLM U) = ContinuousLinearMapWOT.ofCLM (star U) := rfl
  have h := (continuous_star.tendsto
    (ContinuousLinearMapWOT.ofCLM (ρ (S (star x))))).comp (hT (star x))
  change Tendsto (fun b => star (ContinuousLinearMapWOT.ofCLM (ρ (T b (star x))))) L
    (𝓝 (star (ContinuousLinearMapWOT.ofCLM (ρ (S (star x)))))) at h
  simpa only [hstar, starConjugate_apply, map_star] using h

/-- The second limit can also be supplied as a right-column limit for the conjugated input. -/
theorem tendsto_leftAverage_of_rightAverage {L : Filter B} (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (j : P →⋆ₐ[ℂ] A) (a : B → RightColumn P) (T U : A →L[ℂ] P)
    (hU : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (rightAverage j (a b).entry (starConjugate T) x))) L
        (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (U x))))) (x : A) :
    Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (leftAverage j (a b) T x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (starConjugate U x)))) := by
  simpa only [leftAverage_eq_starConjugate] using tendsto_starConjugate ρ hU x

/-- Pointwise weak convergence implies weak convergence on every
fixed finite rectangular amplification. -/
theorem tendsto_amplify {L : Filter B} (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (X : Matrix m n A) {T : B → A →L[ℂ] P} {S : A →L[ℂ] P}
    (hT : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (T b x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (S x))))) :
    Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (amplify ρ (T b) X)) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (amplify ρ S X))) := by
  let f (b : B) (i : m) (k : n) := ContinuousLinearMapWOT.ofCLM (ρ (T b (X i k)))
  let g (i : m) (k : n) := ContinuousLinearMapWOT.ofCLM (ρ (S (X i k)))
  have hf : Tendsto f L (𝓝 g) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => hT (X i k)
  exact (continuous_rectangleWOT.tendsto g).comp hf

private def quadraticCoefficient (v : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun Y := ⟪v, Y v⟫_ℂ
  map_add' X Y := by simp [inner_add_right]
  map_smul' c X := by simp [inner_smul_right]

/-- The real part of the diagonal vector coefficient of a concrete block. -/
def realCoefficient (Y : H →L[ℂ] H) (v : H) : ℝ := (quadraticCoefficient v Y).re

omit [CompleteSpace H] in
theorem realCoefficient_le_norm (Y : H →L[ℂ] H) (v : H) :
    realCoefficient Y v ≤ ‖Y‖ * ‖v‖ ^ 2 := by
  change (⟪v, Y v⟫_ℂ).re ≤ _
  calc
    _ ≤ ‖⟪v, Y v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖Y v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Y‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Y.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace H] in
theorem realCoefficient_mono {Y Z : H →L[ℂ] H} (hYZ : Y ≤ Z) (v : H) :
    realCoefficient Y v ≤ realCoefficient Z v := by
  have h := ((ContinuousLinearMap.le_def).mp hYZ).re_inner_nonneg_right v
  change 0 ≤ (⟪v, (Z - Y) v⟫_ℂ).re at h
  change (⟪v, Y v⟫_ℂ).re ≤ (⟪v, Z v⟫_ℂ).re
  simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using h

theorem le_of_realCoefficient_le {Y Z : H →L[ℂ] H}
    (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z)
    (h : ∀ v, realCoefficient Y v ≤ realCoefficient Z v) : Y ≤ Z := by
  apply ContinuousLinearMap.le_def.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hZ.sub hY, fun v => ?_⟩
  change 0 ≤ RCLike.re ⟪(Z - Y) v, v⟫_ℂ
  rw [inner_re_symm (𝕜 := ℂ)]
  change 0 ≤ (⟪v, (Z - Y) v⟫_ℂ).re
  have h' := h v
  change (⟪v, Y v⟫_ℂ).re ≤ (⟪v, Z v⟫_ℂ).re at h'
  simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using h'

theorem realCoefficient_adjoint (Y : H →L[ℂ] H) (v : H) :
    realCoefficient Y.adjoint v = realCoefficient Y v := by
  change (⟪v, Y.adjoint v⟫_ℂ).re = (⟪v, Y v⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) _ _

theorem tendsto_realCoefficient {F : Filter B} {Y : B → H →L[ℂ] H} {Z : H →L[ℂ] H}
    (h : Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (Y b)) F
      (𝓝 (ContinuousLinearMapWOT.ofCLM Z))) (v : H) :
    Tendsto (fun b => realCoefficient (Y b) v) F (𝓝 (realCoefficient Z v)) :=
  (Complex.continuous_re.tendsto _).comp
    ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp h) v v)

theorem amplify_concat {k : ℕ} (hk : 0 < k) (a : Fin k → RightColumn P)
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) (X : Matrix m n A) :
    amplify ρ (pairedAverage j (concatColumn hk a) (concatColumn hk a) T) X =
      ((k : ℂ)^2)⁻¹ • ∑ i : Fin k, ∑ l : Fin k, amplify ρ (pairedAverage j (a i) (a l) T) X := by
  have h : pairedAverage j (concatColumn hk a) (concatColumn hk a) T =
      ((k : ℂ)^2)⁻¹ • ∑ i : Fin k, ∑ l : Fin k, pairedAverage j (a i) (a l) T := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [smul_apply, sum_apply] using pairedAverage_concat hk a j T x
  simpa only [map_smul, map_sum, amplifyLinear_apply] using congrArg (amplifyLinear ρ X) h

omit [Fintype m] in
theorem amplify_hermitianPart_of_selfAdjoint (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : A →L[ℂ] P) (X : Matrix n n A) (hX : X.conjTranspose = X) :
    amplify ρ (hermitianPart T) X = (2 : ℂ)⁻¹ • (amplify ρ T X + (amplify ρ T X).adjoint) := by
  change amplifyLinear ρ X ((2 : ℂ)⁻¹ • (T + starConjugate T)) = _
  rw [map_smul, map_add]
  simp only [amplifyLinear_apply, amplify_adjoint, hX]

omit [Fintype m] in
theorem amplify_selfAdjoint (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : A →L[ℂ] P)
    (hT : ∀ x, T (star x) = star (T x)) (X : Matrix n n A) (hX : X.conjTranspose = X) :
    IsSelfAdjoint (amplify ρ T X) := by
  have ht : starConjugate T = T := by
    ext x
    simp only [starConjugate_apply, hT, star_star]
  change star (amplify ρ T X) = _
  rw [ContinuousLinearMap.star_eq_adjoint, amplify_adjoint, hX, ht]

omit [Fintype m] in
theorem amplify_paired_adjoint (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (j : P →⋆ₐ[ℂ] A)
    (T : A →L[ℂ] P) (hT : ∀ x, T (star x) = star (T x))
    (a b : RightColumn P) (X : Matrix n n A) (hX : X.conjTranspose = X) :
    (amplify ρ (pairedAverage j a b T) X).adjoint = amplify ρ (pairedAverage j b a T) X := by
  have ht : starConjugate (pairedAverage j a b T) = pairedAverage j b a T := by
    ext x
    simp only [starConjugate_apply, pairedAverage_star j a b T hT, star_star]
  rw [amplify_adjoint, hX, ht]

omit [Fintype m] in
theorem realCoefficient_hermitianPart_of_selfAdjoint (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : A →L[ℂ] P) (X : Matrix n n A) (hX : X.conjTranspose = X)
    (v : PiLp 2 fun _ : n => H) :
    realCoefficient (amplify ρ (hermitianPart T) X) v = realCoefficient (amplify ρ T X) v := by
  rw [amplify_hermitianPart_of_selfAdjoint ρ T X hX]
  simp only [realCoefficient, map_smul, map_add, smul_eq_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re]
  have hh := realCoefficient_adjoint (amplify ρ T X) v
  unfold realCoefficient at hh
  rw [hh]
  ring

omit [Fintype m] in
theorem realCoefficient_concat {k : ℕ} (hk : 0 < k) (a : B → RightColumn P) (f : Fin k → B)
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) (X : Matrix n n A)
    (v : PiLp 2 fun _ : n => H) :
    realCoefficient (amplify ρ
      (pairedAverage j (concatColumn hk (a ∘ f)) (concatColumn hk (a ∘ f)) T) X) v =
    pairMean (fun b c => realCoefficient (amplify ρ (pairedAverage j (a b) (a c) T) X) v) f := by
  rw [amplify_concat hk (a ∘ f) ρ j T X]
  simp only [realCoefficient, map_smul, map_sum, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum,
    Function.comp_apply, pairMean, div_eq_mul_inv, mul_comm]

end Observations

section Transfer

variable {P A H B : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The content of the two-sided transfer: a Hermitian tester with a
full matrix floor passes that floor to the Hermitian part of the iterated
limit. The pointwise WOT limits of both one-sided operations must use
the same column family and the same nontrivial filter. Only a uniform
norm bound on the paired diagonal at each fixed matrix is needed here. -/
theorem matrixFloor_hermitianPart_of_iterated_wot (L : Filter B) [L.NeBot]
    (a : B → RightColumn P) (j : P →⋆ₐ[ℂ] A) (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hρ : Function.Injective ρ) (T R E : A →L[ℂ] P) {δ : ℝ}
    (hStar : ∀ x, T (star x) = star (T x)) (hFloor : MatrixFloor j ρ T δ)
    (hR : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (rightAverage j (a b).entry T x))) L (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (R x)))))
    (hE : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (leftAverage j (a b) R x))) L (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (E x)))))
    (hDiag : ∀ (n : Type) [Fintype n] (X : Matrix n n P), ∃ M : ℝ, ∀ b,
      ‖amplify ρ (pairedAverage j (a b) (a b) T) (X.map j)‖ ≤ M) :
    MatrixFloor j ρ (hermitianPart E) δ := by
  intro n _ X hX0 hX1
  let Y := X.map j
  have hX : X.conjTranspose = X :=
    matrixOp_injective ρ hρ ((matrixOp_conjTranspose ρ X).trans
      (IsSelfAdjoint.of_nonneg hX0).adjoint_eq)
  have hY : Y.conjTranspose = Y := by
    ext i k
    simpa only [Y, Matrix.map_apply, Matrix.conjTranspose_apply, map_star] using
      congrArg (fun Z : Matrix n n P => j (Z i k)) hX
  let F := matrixOp ρ X - (δ : ℂ) • 1
  have hs : IsSelfAdjoint ((δ : ℂ) • (1 : (PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : n => H))) := by
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hF : IsSelfAdjoint F := (IsSelfAdjoint.of_nonneg hX0).sub hs
  change F ≤ amplify ρ (hermitianPart E) Y
  apply le_of_realCoefficient_le hF (amplify_selfAdjoint ρ _ (hermitianPart_map_star E) Y hY)
  intro v
  rw [realCoefficient_hermitianPart_of_selfAdjoint ρ E Y hY]
  let obs (b c : B) := realCoefficient (amplify ρ (pairedAverage j (a b) (a c) T) Y) v
  let middle (b : B) := realCoefficient (amplify ρ (leftAverage j (a b) R) Y) v
  apply le_of_triangular_averages L obs middle
  · intro b
    exact tendsto_realCoefficient
      (tendsto_amplify ρ Y (tendsto_leftAverage ρ j (a b) hR)) v
  · exact tendsto_realCoefficient (tendsto_amplify ρ Y hE) v
  · intro b c
    change realCoefficient (amplify ρ (pairedAverage j (a b) (a c) T) Y) v =
      realCoefficient (amplify ρ (pairedAverage j (a c) (a b) T) Y) v
    rw [← amplify_paired_adjoint ρ j T hStar (a b) (a c) Y hY, realCoefficient_adjoint]
  · obtain ⟨M, hM⟩ := hDiag n X
    exact ⟨M * ‖v‖ ^ 2, fun b => (realCoefficient_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM b) (sq_nonneg _))⟩
  · intro m hm f
    change realCoefficient F v ≤ pairMean
      (fun b c => realCoefficient (amplify ρ (pairedAverage j (a b) (a c) T) Y) v) f
    rw [← realCoefficient_concat hm a f ρ j T Y v]
    exact realCoefficient_mono (hFloor.paired_same (concatColumn hm (a ∘ f)) n X hX0 hX1) v

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The genuine spatial cb cap supplies the required diagonal estimate. -/
theorem matrixFloor_hermitianPart_of_iterated_wot_of_rectangularCap (L : Filter B) [L.NeBot]
    (a : B → RightColumn P) (j : P →⋆ₐ[ℂ] A) (σ : A →⋆ₐ[ℂ] (G →L[ℂ] G))
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ) (T R E : A →L[ℂ] P) {δ C : ℝ}
    (hStar : ∀ x, T (star x) = star (T x)) (hFloor : MatrixFloor j ρ T δ)
    (hCap : RectangularCap σ ρ T C) (hC : 0 ≤ C)
    (hR : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (rightAverage j (a b).entry T x))) L (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (R x)))))
    (hE : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (leftAverage j (a b) R x))) L (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (E x))))) :
    MatrixFloor j ρ (hermitianPart E) δ := by
  apply matrixFloor_hermitianPart_of_iterated_wot L a j ρ hρ T R E hStar hFloor hR hE
  intro n _ X
  exact ⟨C * ‖matrixOp σ (X.map j)‖, fun b => hCap.paired hC j (a b) (a b) n n (X.map j)⟩


/-- A spatial rectangular cap is closed under pointwise WOT limits. -/
theorem RectangularCap.wot_limit {L : Filter B} [L.NeBot]
    {σ : A →⋆ₐ[ℂ] (G →L[ℂ] G)} {ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {T : B → A →L[ℂ] P} {S : A →L[ℂ] P} {C : ℝ}
    (hT : ∀ b, RectangularCap σ ρ (T b) C)
    (hlim : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (T b x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (S x))))) :
    RectangularCap σ ρ S C := by
  intro m n _ _ X
  exact (isClosed_opNorm_le (C * ‖matrixOp σ X‖)).mem_of_tendsto
    (tendsto_amplify ρ X hlim) (Eventually.of_forall fun b => hT b m n X)

/-- Conjugating both sides of a map by star preserves the spatial cap. -/
theorem RectangularCap.star_conjugate
    {σ : A →⋆ₐ[ℂ] (G →L[ℂ] G)} {ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {T : A →L[ℂ] P} {C : ℝ} (hT : RectangularCap σ ρ T C) :
    RectangularCap σ ρ (starConjugate T) C := by
  intro m n _ _ X
  have hX : amplify ρ (starConjugate T) X = (amplify ρ T X.conjTranspose).adjoint := by
    rw [amplify_adjoint, Matrix.conjTranspose_conjTranspose]
  rw [hX, LinearIsometryEquiv.norm_map]
  simpa only [matrixOp_conjTranspose, LinearIsometryEquiv.norm_map] using hT n m X.conjTranspose

theorem RectangularCap.hermitian
    {σ : A →⋆ₐ[ℂ] (G →L[ℂ] G)} {ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {T : A →L[ℂ] P} {C : ℝ} (hT : RectangularCap σ ρ T C) :
    RectangularCap σ ρ (hermitianPart T) C := by
  intro m n _ _ X
  change ‖amplifyLinear ρ X ((2 : ℂ)⁻¹ • (T + starConjugate T))‖ ≤ _
  simp only [map_smul, map_add, amplifyLinear_apply]
  let V := amplify ρ T X + amplify ρ (starConjugate T) X
  change ‖(2 : ℂ)⁻¹ • V‖ ≤ _
  calc
    ‖(2 : ℂ)⁻¹ • V‖ ≤ ‖(2 : ℂ)⁻¹‖ * ‖V‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ C * ‖matrixOp σ X‖ := by
      rw [show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
      have hle := norm_add_le (amplify ρ T X) (amplify ρ (starConjugate T) X)
      dsimp only [V]
      linarith [hT m n X, hT.star_conjugate m n X]

/-- The same spatial cb bound passes to the iterated limit and to its Hermitian part. -/
theorem RectangularCap.iterated_wot_hermitian (L : Filter B) [L.NeBot]
    (a : B → RightColumn P) (j : P →⋆ₐ[ℂ] A)
    {σ : A →⋆ₐ[ℂ] (G →L[ℂ] G)} {ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {T R E : A →L[ℂ] P} {C : ℝ} (hT : RectangularCap σ ρ T C) (hC : 0 ≤ C)
    (hR : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (rightAverage j (a b).entry T x))) L (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (R x)))))
    (hE : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM
      (ρ (leftAverage j (a b) R x))) L (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (E x))))) :
    RectangularCap σ ρ (hermitianPart E) C := by
  apply RectangularCap.hermitian
  refine RectangularCap.wot_limit ?_ hE
  intro b
  exact RectangularCap.wot_limit (fun c => hT.paired hC j (a b) (a c))
    (tendsto_leftAverage ρ j (a b) hR)

private theorem vonNeumann_normClosed {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (N : VonNeumannAlgebra K) :
    IsClosed (N.toStarSubalgebra : Set (K →L[ℂ] K)) := by
  rw [N.coe_toStarSubalgebra, ← N.centralizer_centralizer]
  exact Set.isClosed_centralizer _

attribute [local instance] vonNeumann_normClosed

/-- Convert the concrete finite-index orbit convention to the spatial
rectangular cap used for paired columns. -/
theorem rectangularCap_of_concrete {N : VonNeumannAlgebra G} {M : VonNeumannAlgebra H}
    {T : N.toStarSubalgebra →L[ℂ] M.toStarSubalgebra} {C : ℝ}
    (hT : RectangularBound C (PointwiseWOT.ofBoundedLinearMap M T)) :
    RectangularCap (A := N.toStarSubalgebra) (P := M.toStarSubalgebra)
      N.toStarSubalgebra.subtype M.toStarSubalgebra.subtype T C := by
  intro m n _ _ X
  exact rectangularBound_of_finite hT X

end Transfer

end
end ExpectationGap.TwoSidedFloor
