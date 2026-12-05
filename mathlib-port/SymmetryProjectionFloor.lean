import ExpectationGapStatement
import HermitianSymmetrization
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Projection floor from the symmetry-only defect

For a unital tester the error on `e + e - 1` is twice the error on
the projection `e`. Hermitian symmetrization then turns the bound into
an order floor. The convex-hull step below also treats norm limits of
finite convex combinations of projections. It does not assert that an
arbitrary effect has such approximants.
-/

open scoped BigOperators

namespace ExpectationGap.Statement

open Candidate2Hermitian

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]

private theorem symmetry_norm_le_one {U : Type*} [CStarAlgebra U] (u : U)
    (hu : star u = u) (hu₂ : u * u = 1) : ‖u‖ ≤ 1 := by
  by_cases h : Nontrivial U
  · let _ := h
    exact (CStarRing.norm_of_mem_unitary (show u ∈ unitary U from
      ⟨by rwa [hu], by rwa [hu]⟩)).le
  · let _ : Subsingleton U := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim u 0, norm_zero]
    exact zero_le_one

theorem symmetry_test_le_symDefect (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) (u : P)
    (hu : star u = u) (hu₂ : u * u = 1) : ‖T (j u) - u‖ ≤ symDefect j T := by
  apply le_csSup
  · refine ⟨‖T‖ + 1, ?_⟩
    rintro _ ⟨v, hvs, hv₂, rfl⟩
    have hj : ‖j v‖ ≤ 1 := symmetry_norm_le_one (j v)
      (by rw [← map_star, hvs]) (by rw [← map_mul, hv₂, map_one])
    calc
      ‖T (j v) - v‖ ≤ ‖T (j v)‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + 1 := add_le_add
        ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hj))
        (symmetry_norm_le_one v hvs hv₂)
  · exact ⟨u, hu, hu₂, rfl⟩

theorem symDefect_hermitianPart_le (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) :
    symDefect j (hermitianPart T) ≤ symDefect j T := by
  apply csSup_le
  · exact ⟨‖hermitianPart T (j 1) - 1‖, 1, star_one _, mul_one _, rfl⟩
  · rintro _ ⟨u, hu, hu₂, rfl⟩
    have hua : IsSelfAdjoint u := hu
    exact (selfAdjoint_test_le T (hua.map j) hua).trans
      (symmetry_test_le_symDefect j T u hu hu₂)

/-- The unsubtracted unit cancels in the error on the symmetry of a projection. -/
theorem projection_test_le_half_symDefect (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P)
    (hT : boundedUnital T) (e : P) (he : IsStarProjection e) :
    ‖T (j e) - e‖ ≤ symDefect j T / 2 := by
  let u : P := e + e - 1
  have hs : star u = u := by simp [u, he.isSelfAdjoint.star_eq]
  have h₂ : u * u = 1 := by
    simp only [u, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, he.isIdempotentElem.eq]
    abel
  have hT₁ : T 1 = 1 := hT
  have hdiff : T (j u) - u = (2 : ℂ) • (T (j e) - e) := by
    simp only [u, map_sub, map_add, map_one, hT₁, two_smul]
    abel
  have h := symmetry_test_le_symDefect j T u hs h₂
  rw [hdiff, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  exact (le_div_iff₀ zero_lt_two).2 (by simpa only [mul_comm] using h)

/-- Norm continuity extends the symmetry bound to the closed convex hull of the projections. -/
theorem closedConvexHull_projection_test_le_half_symDefect
    (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j) (T : A →L[ℂ] P) (hT : boundedUnital T)
    {a : P} (ha : a ∈ closedConvexHull ℝ {e : P | IsStarProjection e}) :
    ‖T (j a) - a‖ ≤ symDefect j T / 2 := by
  let D := T.comp (boundedInclusion j hj) - ContinuousLinearMap.id ℂ P
  let C := Metric.closedBall (0 : P) (symDefect j T / 2)
  have hconv : Convex ℝ (D ⁻¹' C) :=
    (convex_closedBall (0 : P) (symDefect j T / 2)).linear_preimage
      (D.restrictScalars ℝ).toLinearMap
  have hclosed : IsClosed (D ⁻¹' C) := Metric.isClosed_closedBall.preimage D.continuous
  have hproj : {e : P | IsStarProjection e} ⊆ D ⁻¹' C := by
    intro e he
    exact mem_closedBall_zero_iff.mpr (projection_test_le_half_symDefect j T hT e he)
  exact mem_closedBall_zero_iff.mp (closedConvexHull_min hproj hconv hclosed ha)

theorem projection_combination_mem_closedConvexHull {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (e : ι → P) (hw : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (he : ∀ i ∈ s, IsStarProjection (e i)) :
    (∑ i ∈ s, w i • e i) ∈ closedConvexHull ℝ {e : P | IsStarProjection e} := by
  exact convex_closedConvexHull.sum_mem hw hw₁ fun i hi => subset_closedConvexHull (he i hi)

section Ordered

variable [PartialOrder P] [StarOrderedRing P]

private theorem hermitianPart_floor_of_norm_test (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P)
    (a : P) (ha : IsSelfAdjoint a) {d : ℝ} (hd : ‖T (j a) - a‖ ≤ d) :
    a - algebraMap ℝ P d ≤ hermitianPart T (j a) := by
  have hja := ha.map j
  have hsa := ha.sub (hermitianPart_selfAdjoint T hja)
  have hn : ‖a - hermitianPart T (j a)‖ ≤ d := by
    rw [norm_sub_rev]
    exact (selfAdjoint_test_le T hja ha).trans hd
  exact sub_le_comm.mp ((hsa.le_algebraMap_norm_self _).trans (algebraMap_mono P hn))

/-- Only selfadjoint-unitary tests are needed for the projection lower floor. -/
theorem projection_floor_of_symDefect (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P)
    (hT : boundedUnital T) (e : P) (he : IsStarProjection e) :
    e - algebraMap ℝ P (symDefect j T / 2) ≤ hermitianPart T (j e) :=
  hermitianPart_floor_of_norm_test j T e he.isSelfAdjoint
    (projection_test_le_half_symDefect j T hT e he)

theorem closedConvexHull_projection_floor_of_symDefect
    (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j) (T : A →L[ℂ] P) (hT : boundedUnital T)
    (a : P) (ha : IsSelfAdjoint a) (hac : a ∈ closedConvexHull ℝ {e : P | IsStarProjection e}) :
    a - algebraMap ℝ P (symDefect j T / 2) ≤ hermitianPart T (j a) :=
  hermitianPart_floor_of_norm_test j T a ha
    (closedConvexHull_projection_test_le_half_symDefect j hj T hT hac)

end Ordered

end ExpectationGap.Statement
