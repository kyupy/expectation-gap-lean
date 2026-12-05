import ExpectationGapStatement

/-! Endpoint assembly, conditional on the strict analytic threshold. -/
noncomputable section
namespace ExpectationGap.Statement

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder P] [StarOrderedRing P]
variable {j : P →⋆ₐ[ℂ] A} {hj : Function.Injective j}

theorem opDefect_eq_zero (E : A →L[ℂ] P) (hE : IsExpectation j E) :
    opDefect j hj E = 0 := by
  have hcomp : E.comp (boundedInclusion j hj) = ContinuousLinearMap.id ℂ P := by
    ext p
    exact hE.2.1 p
  simp [opDefect, hcomp]

theorem symDefect_eq_zero (E : A →L[ℂ] P) (hE : IsExpectation j E) :
    symDefect j E = 0 := by
  have hSet :
      {r : ℝ | ∃ u : P, star u = u ∧ u * u = 1 ∧ r = ‖E (j u) - u‖} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, -, -, rfl⟩
      rw [hE.2.1 u, sub_self, norm_zero]
    · rintro rfl
      refine ⟨1, star_one _, one_mul _, ?_⟩
      rw [hE.2.1 1, sub_self, norm_zero]
  rw [symDefect, hSet, csSup_singleton]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder P] [StarOrderedRing P] in
theorem symDefect_le_opDefect (T : A →L[ℂ] P) : symDefect j T ≤ opDefect j hj T := by
  apply csSup_le
  · exact ⟨‖T (j 1) - 1‖, 1, star_one _, one_mul _, rfl⟩
  · rintro _ ⟨u, hstar, hsq, rfl⟩
    let D := T.comp (boundedInclusion j hj) - ContinuousLinearMap.id ℂ P
    change ‖D u‖ ≤ ‖D‖
    have hu : ‖u‖ ≤ 1 := by
      by_cases h : Nontrivial P
      · let _ := h
        exact (CStarRing.norm_of_mem_unitary (show u ∈ unitary P from
          ⟨by rwa [hstar], by rwa [hstar]⟩)).le
      · let _ : Subsingleton P := not_nontrivial_iff_subsingleton.mp h
        rw [Subsingleton.elim u 0, norm_zero]
        exact zero_le_one
    exact (D.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

theorem isLeast_opDefect_zero {admissible : (A →L[ℂ] P) → Prop}
    (E : A →L[ℂ] P) (hE : IsExpectation j E) (hAdm : admissible E) :
    IsLeast {r : ℝ | ∃ T : A →L[ℂ] P, boundedUnital T ∧ admissible T ∧
      r = opDefect j hj T} 0 := by
  refine ⟨⟨E, ?_, hAdm, (opDefect_eq_zero E hE).symm⟩, ?_⟩
  · rw [boundedUnital, ← map_one j]
    exact hE.2.1 1
  · rintro _ ⟨T, -, -, rfl⟩
    exact norm_nonneg _

theorem assemble_opDefect_dichotomy
    (admissible : (A →L[ℂ] P) → Prop)
    (hThreshold : ∀ T : A →L[ℂ] P, boundedUnital T → admissible T →
      opDefect j hj T < 2 → ∃ E : A →L[ℂ] P, IsExpectation j E ∧ admissible E)
    (T₀ : A →L[ℂ] P) (hOne : boundedUnital T₀) (hAdm : admissible T₀)
    (hUpper : opDefect j hj T₀ ≤ 2) :
    HasDichotomy j (opDefect j hj) admissible := by
  constructor
  · rintro ⟨E, hE, hA⟩
    exact isLeast_opDefect_zero E hE hA
  · intro hNo
    have hLower (T : A →L[ℂ] P) (hUnital : boundedUnital T) (hA : admissible T) :
        2 ≤ opDefect j hj T :=
      le_of_not_gt fun ht => hNo (hThreshold T hUnital hA ht)
    refine ⟨⟨T₀, hOne, hAdm, (le_antisymm hUpper (hLower T₀ hOne hAdm)).symm⟩, ?_⟩
    rintro _ ⟨T, hU, hA, rfl⟩
    exact hLower T hU hA

theorem assemble_symDefect_dichotomy
    (admissible : (A →L[ℂ] P) → Prop)
    (hThreshold : ∀ T : A →L[ℂ] P, boundedUnital T → admissible T →
      symDefect j T < 2 → ∃ E : A →L[ℂ] P, IsExpectation j E ∧ admissible E)
    (T₀ : A →L[ℂ] P) (hOne : boundedUnital T₀) (hAdm : admissible T₀)
    (hUpper : opDefect j hj T₀ ≤ 2) :
    HasDichotomy j (symDefect j) admissible := by
  constructor
  · rintro ⟨E, hE, hAE⟩
    refine ⟨⟨E, ?_, hAE, (symDefect_eq_zero E hE).symm⟩, ?_⟩
    · rw [boundedUnital, ← map_one j]
      exact hE.2.1 1
    · rintro _ ⟨T, -, -, rfl⟩
      apply Real.sSup_nonneg
      rintro _ ⟨u, -, -, rfl⟩
      exact norm_nonneg _
  · intro hNo
    have hLower (T : A →L[ℂ] P) (hU : boundedUnital T) (hA : admissible T) :
        2 ≤ symDefect j T := le_of_not_gt fun ht => hNo (hThreshold T hU hA ht)
    have hTop : symDefect j T₀ ≤ 2 := (symDefect_le_opDefect (hj := hj) T₀).trans hUpper
    refine ⟨⟨T₀, hOne, hAdm, (le_antisymm hTop (hLower T₀ hOne hAdm)).symm⟩, ?_⟩
    rintro _ ⟨T, hU, hA, rfl⟩
    exact hLower T hU hA

end ExpectationGap.Statement
