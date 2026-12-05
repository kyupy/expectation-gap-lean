import BoundedSingleAxisMatrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# The concrete rectangular estimate for an orthogonal partial-isometry row

A family of contractions whose ranges are pairwise orthogonal produces the
same finite estimate as a partial-isometry row. This proof does not need the
ranges to sum to a specified central support. It proves the source estimate
before transport through any different faithful corner representation.
-/

noncomputable section

open scoped Classical InnerProductSpace

namespace Candidate2PartialRow

variable {I H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (v : I → E →L[ℂ] H)
variable (hcontr : ∀ i, ‖v i‖ ≤ 1)
variable (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)

include hcontr hortho in
/-- The finite synthesis sum along the row is contractive in ℓ² norm. -/
theorem finite_synthesis_norm_sq_le (s : Finset I) (x : I → E) :
    ‖∑ i ∈ s, v i (x i)‖ ^ 2 ≤ ∑ i ∈ s, ‖x i‖ ^ 2 := by
  let w := fun i => v i (x i)
  have ho (i j : I) (hne : i ≠ j) : ⟪w i,w j⟫_ℂ = 0 := by
    change ⟪v i (x i),v j (x j)⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪x i, ((v i).adjoint.comp (v j)) (x j)⟫_ℂ = 0
    rw [hortho i j hne, zero_apply, inner_zero_right]
  have he : ⟪∑ i ∈ s, w i, ∑ j ∈ s, w j⟫_ℂ = ∑ i ∈ s, ⟪w i,w i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
    exact fun j _ hj => ho i j hj.symm
  have hd : ‖∑ i ∈ s, w i‖ ^ 2 = ∑ i ∈ s, ‖w i‖ ^ 2 := by
    have ht := congrArg Complex.re he
    rw [Complex.re_sum] at ht
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
      (ht.trans (Finset.sum_congr rfl fun _ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _))
  change ‖∑ i ∈ s, w i‖ ^ 2 ≤ _
  rw [hd]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact ((v i).le_opNorm (x i)).trans <|
    mul_le_of_le_one_left (norm_nonneg _) (hcontr i)

include hcontr hortho in
/-- The adjoint analysis map into any finite output set is contractive. -/
theorem finite_analysis_norm_sq_le (s : Finset I) (z : H) :
    ∑ i ∈ s, ‖(v i).adjoint z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let x := fun i => (v i).adjoint z
  let y := ∑ i ∈ s, v i (x i)
  let C := ∑ i ∈ s, ‖x i‖ ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsyn : ‖y‖ ^ 2 ≤ C := finite_synthesis_norm_sq_le v hcontr hortho s x
  have he : (⟪y,z⟫_ℂ).re = C := by
    change (⟪∑ i ∈ s, v i (x i),z⟫_ℂ).re = _
    rw [sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h : C ≤ ‖y‖ * ‖z‖ := by
    rw [← he]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hs : C ^ 2 ≤ C * ‖z‖ ^ 2 := calc
    _ ≤ (‖y‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ hC h 2
    _ = ‖y‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hsyn (sq_nonneg _)
  change C ≤ _
  by_cases hzero : C = 0
  · rw [hzero]; positivity
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hs) (lt_of_le_of_ne hC (Ne.symm hzero))

/-- The original row compression has the asserted rectangular norm bound. -/
def entry (X : H →L[ℂ] H) (i j : I) : E →L[ℂ] E :=
  (v i).adjoint.comp (X.comp (v j))

include hcontr hortho in
theorem concrete_rectangular_estimate (X : H →L[ℂ] H) (x : I →₀ E) (s : Finset I) :
    ∑ i ∈ s, ‖∑ j ∈ x.support, entry v X i j (x j)‖ ^ (2 : ℕ) ≤
      ‖X‖ ^ 2 * (∑ j ∈ x.support, ‖x j‖ ^ (2 : ℕ)) := by
  let y := ∑ j ∈ x.support, v j (x j)
  have hrow (i : I) :
      ∑ j ∈ x.support, entry v X i j (x j) = (v i).adjoint (X y) := by
    simp only [y, map_sum]
    rfl
  simp only [hrow]
  calc
    _ ≤ ‖X y‖ ^ 2 := finite_analysis_norm_sq_le v hcontr hortho s (X y)
    _ ≤ (‖X‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm y) 2
    _ = ‖X‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finite_synthesis_norm_sq_le v hcontr hortho x.support (fun j => x j)) (sq_nonneg _)

include hcontr hortho in
/-- Hence the bounded single-axis source matrix exists with the precise norm cap. -/
theorem exists_concrete_source_matrix (X : H →L[ℂ] H) :
    ∃ T : Candidate2BoundedMatrix.HilbertSum I E →L[ℂ] Candidate2BoundedMatrix.HilbertSum I E,
      ‖T‖ ≤ ‖X‖ ∧ ∀ i j z, T (lp.single 2 j z) i = entry v X i j z :=
  Candidate2BoundedMatrix.exists_bounded_matrix_of_rectangles (entry v X) (norm_nonneg _)
    (concrete_rectangular_estimate v hcontr hortho X)

end Candidate2PartialRow

#print axioms Candidate2PartialRow.finite_synthesis_norm_sq_le
#print axioms Candidate2PartialRow.finite_analysis_norm_sq_le
#print axioms Candidate2PartialRow.concrete_rectangular_estimate
#print axioms Candidate2PartialRow.exists_concrete_source_matrix
