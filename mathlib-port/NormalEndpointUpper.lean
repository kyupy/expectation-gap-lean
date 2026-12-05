import DistinctEntryNormality
import ExpectationGapAssembly

/-! The normal upper witness, including the zero representation. -/
noncomputable section
open scoped Topology
namespace ExpectationGap.MixedCornerExpectation
open ConcreteVectorState DistinctEntryNormality Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem concrete_subsingleton (P : VonNeumannAlgebra H) (hs : Subsingleton H) :
    Subsingleton P.toStarSubalgebra :=
  ⟨fun _ _ => Subtype.ext (ContinuousLinearMap.ext (fun _ => hs.elim _ _))⟩

/-- Both a nonzero Hilbert space and the zero representation admit an upper
witness. Normality is continuity in the two concrete ultraweak topologies. -/
theorem normal_upperWitness (P N : VonNeumannAlgebra H)
    (i : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hi : Function.Injective i) :
    ∃ T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      boundedUnital T ∧ IsUltraweaklyContinuous P N T ∧ opDefect i hi T ≤ 2 := by
  rcases subsingleton_or_nontrivial H with h | h
  · let _ := concrete_subsingleton P h
    let T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra := 0
    refine ⟨T, Subsingleton.elim _ _, ?_, ?_⟩
    · exact @continuous_const _ _ (ultraweakTopology N) (ultraweakTopology P) (normToWOT P 0)
    · have hd : T.comp (boundedInclusion i hi) - ContinuousLinearMap.id ℂ P.toStarSubalgebra = 0 :=
        ContinuousLinearMap.ext (fun _ => Subsingleton.elim _ _)
      change ‖T.comp (boundedInclusion i hi) - ContinuousLinearMap.id ℂ P.toStarSubalgebra‖ ≤ 2
      rw [hd, norm_zero]
      norm_num
  · let _ := h
    obtain ⟨T, h1, _, hD, hN⟩ := exists_ultraweak_upperWitness N P i hi
    exact ⟨T, h1, hN, hD⟩
end ExpectationGap.MixedCornerExpectation
