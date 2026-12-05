import ReplicaMatrixCompression
import CubeRootOrientation
import Mathlib.Analysis.CStarAlgebra.Hom

/-! The true diagonal in the oriented twirl is small because its input
is itself a scaled diagonal matrix. Bounding the entire twirl by its
unscaled operator norm would lose the replica factor. -/
open CStarMatrix
open scoped BigOperators Matrix ComplexOrder
namespace ExpectationGap.ReplicaDiagonalEstimate
open ReplicaMatrixCompression CubeRootOrientation
noncomputable section
set_option linter.unusedSectionVars false
variable {d i A B : Type*} [Fintype d] [DecidableEq d] [Fintype i] [DecidableEq i]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
private abbrev Mat (n D : Type*) := CStarMatrix n n D

private def diagHom : (i → A) →⋆ₙₐ[ℂ] Mat i A where
  toFun x := ofMatrix (Matrix.diagonal x)
  map_zero' := Matrix.diagonal_zero
  map_add' x y := (Matrix.diagonal_add x y).symm
  map_mul' x y := (Matrix.diagonal_mul_diagonal x y).symm
  map_smul' z x := by
    apply CStarMatrix.ext; intro a b
    by_cases h : a = b
    · subst b; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h]
  map_star' x := by
    apply CStarMatrix.ext; intro a b
    by_cases h : a = b
    · subst b; simp [Matrix.diagonal, CStarMatrix.star_apply]
    · simp [Matrix.diagonal, CStarMatrix.star_apply, h, Ne.symm h]

private theorem diagHom_injective : Function.Injective (diagHom (i := i) (A := A)) := by
  intro x y he; funext a
  have := congrArg (fun z : Mat i A => z a a) he
  change Matrix.diagonal x a a = Matrix.diagonal y a a at this
  simpa using this

theorem norm_diag (x : i → A) : ‖ofMatrix (Matrix.diagonal x)‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map diagHom diagHom_injective x

def trueDiag (X : Mat i A) : Mat i A := ofMatrix (Matrix.diagonal fun j => X j j)

theorem norm_trueDiag_le (X : Mat i A) : ‖trueDiag X‖ ≤ ‖X‖ := by
  unfold trueDiag
  rw [norm_diag]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => CStarMatrix.norm_entry_le_norm)

theorem sameGradePart_diag (X : Mat i A) (u : i) : sameGradePart u u X = trueDiag X := by
  classical
  apply CStarMatrix.ext; intro a b
  change (if grade u u = grade a b then X a b else 0) = if a=b then X a a else 0
  by_cases h : a=b
  · subst b
    have hg : grade u u = grade a a := by ext s; simp
    simp [hg]
  · have hg : grade u u ≠ grade a b := by
      intro hh
      obtain ⟨ha,hb⟩ := (grade_eq_iff_of_offDiagonal a b u u h).mp hh.symm
      exact h (ha.trans hb.symm)
    simp [hg,h]

theorem phaseTwirl_diag (T : (Mat i A) →L[ℂ] (Mat i B)) (X : Mat i A) (u : i) :
    phaseTwirl T X u u = T (trueDiag X) u u := by
  rw [phaseTwirl_entry, sameGradePart_diag]

theorem norm_trueDiag_clone_le (k : ℕ) (X : Mat d A) :
    ‖trueDiag (clone k X)‖ ≤ ‖X‖ / (k : ℝ) := by
  unfold trueDiag
  rw [norm_diag]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).mpr
  intro j
  change ‖(k : ℂ)⁻¹ • X j.2 j.2‖ ≤ _
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left CStarMatrix.norm_entry_le_norm (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Each actual diagonal output is at most C ||X||/k, uniformly in
the number of base coordinates. The bound is pointwise in norm. -/
theorem norm_phaseTwirl_clone_diagonal_le (k : ℕ) (X : Mat d A)
    (T : (Mat (Fin k × d) A) →L[ℂ] (Mat (Fin k × d) B)) (p : Fin k × d) :
    ‖phaseTwirl T (clone k X) p p‖ ≤ ‖T‖ * ‖X‖ / (k : ℝ) := by
  rw [phaseTwirl_diag, mul_div_assoc]
  exact CStarMatrix.norm_entry_le_norm.trans ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_trueDiag_clone_le _ _) (norm_nonneg _)))

end
end ExpectationGap.ReplicaDiagonalEstimate
