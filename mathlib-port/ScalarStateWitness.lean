import ExpectationGapStatement
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Ordinary scalar-state upper witness

For a unital inclusion `j : P →⋆ₐ[ℂ] A`, the tester `x ↦ φ(x) • 1`
associated to a state of `A` has operator defect at most two. The final
existence theorem also covers the zero algebra, which has no state.
No normality of the functional or the tester is asserted.
-/

noncomputable section
open scoped ComplexOrder

namespace ExpectationGap.Statement

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]

/-- A scalar functional followed by the inclusion of scalars into the target. -/
def scalarUnitTester (φ : A →L[ℂ] ℂ) : A →L[ℂ] P :=
  φ.smulRight 1

@[simp] theorem scalarUnitTester_apply (φ : A →L[ℂ] ℂ) (x : A) :
    scalarUnitTester (P := P) φ x = φ x • (1 : P) := rfl

theorem scalarUnitTester_boundedUnital (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) :
    boundedUnital (scalarUnitTester (P := P) φ) := by
  change φ 1 • (1 : P) = 1
  rw [hφ, one_smul]

/-- Even for a degenerate target, taking scalar multiples of the unit is contractive. -/
theorem scalarUnitTester_norm_le_one (φ : A →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    ‖scalarUnitTester (P := P) φ‖ ≤ 1 := by
  have hunit : ‖(1 : P)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial P with h | h
    · rw [h.elim (1 : P) 0, norm_zero]
      exact zero_le_one
    · exact CStarRing.norm_one.le
  rw [scalarUnitTester, ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_of_le_one_right (norm_nonneg _) hunit).trans hφ

/-- This estimate only needs contractivity, not unitality or positivity. -/
theorem opDefect_le_two_of_contractive (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P) (hT : ‖T‖ ≤ 1) : opDefect j hj T ≤ 2 := by
  have hjc : ‖boundedInclusion j hj‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖j p‖ ≤ 1 * ‖p‖
    rw [one_mul, NonUnitalStarAlgHom.norm_map j hj p]
  have hcomp : ‖T.comp (boundedInclusion j hj)‖ ≤ 1 :=
    (T.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _) hjc).trans hT)
  calc
    opDefect j hj T ≤ ‖T.comp (boundedInclusion j hj)‖ + ‖ContinuousLinearMap.id ℂ P‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hcomp ContinuousLinearMap.norm_id_le
    _ = 2 := by norm_num

theorem scalarUnitTester_opDefect_le_two (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (φ : A →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) : opDefect j hj (scalarUnitTester φ) ≤ 2 :=
  opDefect_le_two_of_contractive j hj _ (scalarUnitTester_norm_le_one φ hφ)

/-- Complex Hahn–Banach at the unit: a normalized norm-one functional. -/
theorem exists_normOne_unital_functional (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    ∃ φ : A →L[ℂ] ℂ, ‖φ‖ = 1 ∧ φ 1 = 1 := by
  obtain ⟨φ, hn, h1⟩ := exists_dual_vector' ℂ (1 : A)
  exact ⟨φ, hn, by simpa using h1⟩

/-- In the C⋆ order the Hahn–Banach witness is a genuine positive state. -/
theorem exists_positive_state (A : Type*) [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] :
    ∃ φ : A →P[ℂ] ℂ, ‖(φ : A →L[ℂ] ℂ)‖ = 1 ∧ φ 1 = 1 := by
  obtain ⟨φ, hn, h1⟩ := exists_normOne_unital_functional A
  have hm : Monotone φ := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by simp [hn, h1])
  exact ⟨{ __ := φ, monotone' := hm }, hn, h1⟩

/-- An upper witness for the ordinary defect, including zero algebras.
In the nontrivial case it can be taken to be the scalar-state tester. -/
theorem exists_boundedUnital_contractive_opDefect_le_two
    (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    ∃ T : A →L[ℂ] P, boundedUnital T ∧ ‖T‖ ≤ 1 ∧ opDefect j hj T ≤ 2 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton P := hj.subsingleton
    refine ⟨0, Subsingleton.elim _ _, by simp, ?_⟩
    exact opDefect_le_two_of_contractive j hj 0 (by simp)
  · obtain ⟨φ, hn, h1⟩ := exists_normOne_unital_functional A
    exact ⟨scalarUnitTester φ, scalarUnitTester_boundedUnital φ h1,
      scalarUnitTester_norm_le_one φ hn.le, scalarUnitTester_opDefect_le_two j hj φ hn.le⟩

end ExpectationGap.Statement
