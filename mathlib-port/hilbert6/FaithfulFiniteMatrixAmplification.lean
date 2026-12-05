import ConcretePartialIsometryRow
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Finite square matrix amplification on actual Hilbert spaces

The norm of a finite matrix over a C⋆-algebra is the operator norm of
its amplification in any faithful representation on a complex Hilbert
space. Nonunital faithful representations are covered.
-/

noncomputable section
open scoped Classical InnerProductSpace

namespace Candidate2FiniteAmp

variable {n P H : Type*} [Fintype n] [CStarAlgebra P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev SumSpace (n H : Type*) [NormedAddCommGroup H] := lp (fun _ : n => H) 2

/-- The actual finite matrix action on the Hilbert sum. -/
def matrixOperator (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n P) :
    SumSpace n H →L[ℂ] SumSpace n H :=
  ∑ i, (lp.singleContinuousLinearMap ℂ (fun _ : n => H) 2 i).comp
    (∑ j, (π (M i j)).comp (lp.evalCLM ℂ (fun _ : n => H) 2 j))

theorem matrixOperator_apply (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n P)
    (x : SumSpace n H) (i : n) :
    matrixOperator π M x i = ∑ j, π (M i j) (x j) := by
  simp only [matrixOperator, sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
  rw [Finset.sum_pi_single, ite_eq_left (Finset.mem_univ _)]
  rfl

/-- The composite of finite matrix formation and the representation is a
nonunital star algebra hom into genuine bounded Hilbert operators. -/
def representMatrix (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix n n P →⋆ₙₐ[ℂ] (SumSpace n H →L[ℂ] SumSpace n H) where
  toFun := matrixOperator π
  map_zero' := by ext x i; simp [matrixOperator_apply]
  map_add' M N := by ext x i; simp [matrixOperator_apply, map_add, Finset.sum_add_distrib]
  map_smul' z M := by ext x i; simp [matrixOperator_apply, map_smul, Finset.smul_sum]
  map_mul' M N := by
    ext x i
    change matrixOperator π (M*N) x i = matrixOperator π M (matrixOperator π N x) i
    simp only [matrixOperator_apply, CStarMatrix.mul_apply, map_sum, map_mul,
      sum_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact Finset.sum_comm
  map_star' M := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [lp.inner_eq_tsum, tsum_fintype, matrixOperator_apply, CStarMatrix.star_apply,
      map_star, ContinuousLinearMap.star_eq_adjoint, inner_sum, sum_inner,
      ContinuousLinearMap.adjoint_inner_right]
    exact Finset.sum_comm

theorem matrixOperator_single (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n P)
    (i j : n) (ξ : H) : matrixOperator π M (lp.single 2 j ξ) i = π (M i j) ξ := by
  rw [matrixOperator_apply, Finset.sum_eq_single j]
  · rw [lp.single_apply_self]
  · intro k _ h
    rw [lp.single_apply_ne _ _ _ h, map_zero]
  · simp

theorem representMatrix_injective (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    Function.Injective (representMatrix (n := n) π) := by
  intro M N h
  ext i j
  apply hπ
  apply ContinuousLinearMap.ext
  intro ξ
  have he := congrArg (fun T : SumSpace n H →L[ℂ] SumSpace n H =>
    T (lp.single 2 j ξ) i) h
  change matrixOperator π M (lp.single 2 j ξ) i = matrixOperator π N (lp.single 2 j ξ) i at he
  simpa only [matrixOperator_single] using he

variable [PartialOrder P] [StarOrderedRing P]

/-- An exact equality, not merely an upper bound on the amplified norm. -/
theorem norm_matrixOperator (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (M : CStarMatrix n n P) :
    ‖matrixOperator π M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (representMatrix π) (representMatrix_injective π hπ) M


section Transfer

variable {E K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Matrix norm does not depend on the faithful representation. -/
theorem norm_faithful_finite_matrix_transfer
    (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h₀ : Function.Injective π₀) (hπ : Function.Injective π) (M : CStarMatrix n n P) :
    ‖matrixOperator π M‖ = ‖matrixOperator π₀ M‖ :=
  (norm_matrixOperator π hπ M).trans (norm_matrixOperator π₀ h₀ M).symm

/-- Transfer the concrete partial-isometry-row bound to any faithful
representation of the corner. The index is a finite selected square;
one can take the union of finite input and output sets. -/
theorem norm_matrixOperator_of_partial_row
    (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h₀ : Function.Injective π₀) (hπ : Function.Injective π)
    (M : CStarMatrix n n P) (X : K →L[ℂ] K)
    (v : n → E →L[ℂ] K)
    (hcontr : ∀ i, ‖v i‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)
    (hentry : ∀ i j, π₀ (M i j) = Candidate2PartialRow.entry v X i j) :
    ‖matrixOperator π M‖ ≤ ‖X‖ := by
  rw [norm_faithful_finite_matrix_transfer π₀ π h₀ hπ]
  apply (matrixOperator π₀ M).opNorm_le_bound (norm_nonneg X)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have hnorm (u : SumSpace n E) : ‖u‖ ^ 2 = ∑ i, ‖u i‖ ^ (2 : ℕ) := by
    simpa [Real.rpow_natCast, tsum_fintype] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  let y := ∑ j, v j (x j)
  have hcoord (i : n) : matrixOperator π₀ M x i = (v i).adjoint (X y) := by
    rw [matrixOperator_apply]
    simp only [y, hentry, Candidate2PartialRow.entry, ContinuousLinearMap.comp_apply, map_sum]
  rw [hnorm, mul_pow, hnorm]
  simp only [hcoord]
  calc
    _ ≤ ‖X y‖ ^ 2 := Candidate2PartialRow.finite_analysis_norm_sq_le v hcontr hortho _ (X y)
    _ ≤ (‖X‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm y) 2
    _ = ‖X‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Candidate2PartialRow.finite_synthesis_norm_sq_le v hcontr hortho _ (fun i => x i)) (sq_nonneg _)

end Transfer

end Candidate2FiniteAmp

#print axioms Candidate2FiniteAmp.representMatrix
#print axioms Candidate2FiniteAmp.representMatrix_injective
#print axioms Candidate2FiniteAmp.norm_matrixOperator

#print axioms Candidate2FiniteAmp.norm_faithful_finite_matrix_transfer
#print axioms Candidate2FiniteAmp.norm_matrixOperator_of_partial_row

