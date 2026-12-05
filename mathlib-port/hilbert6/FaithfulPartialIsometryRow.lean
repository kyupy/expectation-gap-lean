import FaithfulFiniteMatrixAmplification

/-!
# Arbitrary-index faithful amplification of a partial-isometry row

A finite rectangle is controlled by the finite square on the union of the
input support and output coordinates. This yields a genuine bounded
single-axis operator in every faithful corner representation.
-/

noncomputable section
open scoped Classical InnerProductSpace

namespace Candidate2FaithfulRow

open Candidate2FiniteAmp

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem norm_sq_eq_sum {n : Type*} [Fintype n] (u : SumSpace n H) :
    ‖u‖ ^ 2 = ∑ i, ‖u i‖ ^ (2 : ℕ) := by
  simpa [Real.rpow_natCast, tsum_fintype] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u

/-- Restrict a vector to the finite coordinate square containing its support. -/
private def restrictInput (x : I →₀ H) (u : Finset I) : SumSpace u H :=
  ⟨fun i => x i, (memℓp_gen_iff (p := 2) (by norm_num)).2
    ((hasSum_fintype _).summable)⟩

variable {P : Type*} [CStarAlgebra P]

/-- A uniform bound on finite square restrictions implies the exact
rectangular bound, for every finite support and finite output set. -/
theorem rectangular_estimate
    (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : I → I → P) {C : ℝ}
    (hsquare : ∀ u : Finset I,
      ‖matrixOperator π (CStarMatrix.ofMatrix (fun i j : u => a i j))‖ ≤ C)
    (x : I →₀ H) (s : Finset I) :
    ∑ i ∈ s, ‖∑ j ∈ x.support, π (a i j) (x j)‖ ^ (2 : ℕ) ≤
      C ^ 2 * ∑ j ∈ x.support, ‖x j‖ ^ (2 : ℕ) := by
  let u := s ∪ x.support
  let y := restrictInput x u
  let T := matrixOperator π (CStarMatrix.ofMatrix (fun i j : u => a i j))
  have hx : x.support ⊆ u := Finset.subset_union_right
  have hs : s ⊆ u := Finset.subset_union_left
  have hcoord (i : u) :
      T y i = ∑ j ∈ x.support, π (a i j) (x j) := by
    rw [show T y i = ∑ j : u, π (a i j) (x j) from matrixOperator_apply _ _ _ _]
    rw [Finset.sum_coe_sort u (fun j => π (a i j) (x j))]
    symm
    apply Finset.sum_subset hx
    intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj, map_zero]
  have hnorm : ‖y‖ ^ 2 = ∑ j ∈ x.support, ‖x j‖ ^ (2 : ℕ) := by
    rw [norm_sq_eq_sum]
    change (∑ j : u, ‖x j‖ ^ (2 : ℕ)) = _
    rw [Finset.sum_coe_sort u (fun j => ‖x j‖ ^ (2 : ℕ))]
    symm
    apply Finset.sum_subset hx
    intro j _ hj
    simp only [Finsupp.notMem_support_iff.mp hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hT : ‖T y‖ ≤ C * ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right (hsquare u) (norm_nonneg _))
  calc
    _ ≤ ∑ i ∈ u, ‖∑ j ∈ x.support, π (a i j) (x j)‖ ^ (2 : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ = ‖T y‖ ^ 2 := by
      rw [norm_sq_eq_sum]
      simp only [hcoord]
      exact (Finset.sum_coe_sort u (fun i =>
        ‖∑ j ∈ x.support, π (a i j) (x j)‖ ^ (2 : ℕ))).symm
    _ ≤ (C * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT 2
    _ = _ := by rw [mul_pow, hnorm]

variable [PartialOrder P] [StarOrderedRing P]

variable {E K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The actual arbitrary-index rectangular estimate in the target corner representation. -/
theorem faithful_partial_row_rectangular_estimate
    (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h₀ : Function.Injective π₀) (hπ : Function.Injective π)
    (a : I → I → P) (X : K →L[ℂ] K) (v : I → E →L[ℂ] K)
    (hcontr : ∀ i, ‖v i‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)
    (hentry : ∀ i j, π₀ (a i j) = Candidate2PartialRow.entry v X i j)
    (x : I →₀ H) (s : Finset I) :
    ∑ i ∈ s, ‖∑ j ∈ x.support, π (a i j) (x j)‖ ^ (2 : ℕ) ≤
      ‖X‖ ^ 2 * ∑ j ∈ x.support, ‖x j‖ ^ (2 : ℕ) := by
  apply rectangular_estimate π a _ x s
  intro u
  exact norm_matrixOperator_of_partial_row π₀ π h₀ hπ _
    X (fun i : u => v i) (fun i => hcontr i)
    (fun i j hij => hortho i j (fun h => hij (Subtype.ext h))) (fun i j => hentry i j)

/-- The matrix entries in any faithful corner representation give a
bounded single-axis operator on the full, arbitrary-index Hilbert sum. -/
theorem exists_faithful_partial_row_matrix
    (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h₀ : Function.Injective π₀) (hπ : Function.Injective π)
    (a : I → I → P) (X : K →L[ℂ] K) (v : I → E →L[ℂ] K)
    (hcontr : ∀ i, ‖v i‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)
    (hentry : ∀ i j, π₀ (a i j) = Candidate2PartialRow.entry v X i j) :
    ∃ T : Candidate2BoundedMatrix.HilbertSum I H →L[ℂ] Candidate2BoundedMatrix.HilbertSum I H,
      ‖T‖ ≤ ‖X‖ ∧ ∀ i j z, T (lp.single 2 j z) i = π (a i j) z :=
  Candidate2BoundedMatrix.exists_bounded_matrix_of_rectangles
    (fun i j => π (a i j)) (norm_nonneg X)
    (faithful_partial_row_rectangular_estimate π₀ π h₀ hπ a X v hcontr hortho hentry)

end Candidate2FaithfulRow

#print axioms Candidate2FaithfulRow.rectangular_estimate
#print axioms Candidate2FaithfulRow.faithful_partial_row_rectangular_estimate
#print axioms Candidate2FaithfulRow.exists_faithful_partial_row_matrix
