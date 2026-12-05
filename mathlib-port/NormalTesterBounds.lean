import ExpectationGapAssembly

/-! Pure norm estimates converting a simultaneous pointwise comparison into the
two distinct tester bounds. The symmetry half uses only selfadjoint tests. -/
noncomputable section
namespace ExpectationGap.NormalTesterBounds
open Statement
variable {A B X C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra X] [CStarAlgebra C]

private theorem symm_norm_le_one (a : C) (ha : star a = a) (ha2 : a*a = 1) : ‖a‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial C with h | h
  · rw [h.elim a 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary (show a ∈ unitary C from ⟨by rwa [ha], by rwa [ha]⟩)).le

/-- There is no comparison of the complex-ball defect to the symmetry defect.
Instead the lifted symmetry is tested as an ambient selfadjoint contraction. -/
theorem both_le (i : B →⋆ₐ[ℂ] A) (hi : Function.Injective i) (k : C →⋆ₐ[ℂ] X) (hk : Function.Injective k)
    (T : A →L[ℂ] B) (W : X →L[ℂ] C)
    (h : ∀ a : C, ∃ b : B, ‖W (k a) - a‖ ≤ ‖T (i b) - b‖ ∧
      ‖b‖ ≤ ‖a‖ ∧ (IsSelfAdjoint a → IsSelfAdjoint b))
    (hs : ∀ b : B, IsSelfAdjoint b → ‖b‖ ≤ 1 → ‖T (i b) - b‖ ≤ symDefect i T) :
    opDefect k hk W ≤ opDefect i hi T ∧ symDefect k W ≤ symDefect i T := by
  constructor
  · let D := T.comp (boundedInclusion i hi) - ContinuousLinearMap.id ℂ B
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
    intro a
    obtain ⟨b, hc, hn, -⟩ := h a
    exact hc.trans ((D.le_opNorm b).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg D)))
  · apply csSup_le
    · exact ⟨‖W (k 1) - 1‖, 1, star_one _, one_mul _, rfl⟩
    · rintro _ ⟨a, ha, ha2, rfl⟩
      obtain ⟨b, hc, hn, hb⟩ := h a
      exact hc.trans (hs b (hb ha) (hn.trans (symm_norm_le_one a ha ha2)))

end ExpectationGap.NormalTesterBounds
