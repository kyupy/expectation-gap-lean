import ActualFiniteNormalTrace
import MixedCornerExpectation
import OrdinaryThresholdFromLiteral

/-! Exact attained zero-or-two endpoint for both defects, first for
normal maps of concrete von Neumann algebras, then for ordinary maps
from a unital C⋆-algebra to a concrete von Neumann range. -/
noncomputable section
open scoped ComplexOrder
set_option maxHeartbeats 1200000

namespace ExpectationGap.Theorem
open ConcreteVectorState Statement DistinctEntryNormality
open OrdinaryCornerDefectTransfer
open OrdinaryThresholdFromLiteral

attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

universe u v

section Normal
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem normal (P N : VonNeumannAlgebra H) (hPN : P ≤ N) :
    let j := TwoSidedUniversalNormality.canonicalInclusion P N hPN
    let hj : Function.Injective j := StarSubalgebra.inclusion_injective _
    HasDichotomy j (opDefect j hj) (IsUltraweaklyContinuous P N) ∧
      HasDichotomy j (symDefect j) (IsUltraweaklyContinuous P N) :=
  MixedCornerExpectation.normal_dichotomies_of_finite_traces P N hPN
    (ActualFiniteNormalTrace.finiteCornersHaveNormalTrace P)

end Normal

theorem literalNormalThreshold_op : LiteralNormalThreshold.{u} .op := by
  intro H _ _ _ X C h W hN hW hd
  exact MixedCornerExpectation.exists_normal_expectation_of_opDefect_lt_two C X h
    (ActualFiniteNormalTrace.finiteCornersHaveNormalTrace C) W hW hN hd

theorem literalNormalThreshold_sym : LiteralNormalThreshold.{u} .sym := by
  intro H _ _ _ X C h W hN hW hd
  exact MixedCornerExpectation.exists_normal_expectation_of_symDefect_lt_two C X h
    (ActualFiniteNormalTrace.finiteCornersHaveNormalTrace C) W hW hN hd

section Ordinary
variable {K : Type v} {A : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem ordinary (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A)
    (hj : Function.Injective j) :
    HasDichotomy j (opDefect j hj) (fun _ => True) ∧
      HasDichotomy j (symDefect j) (fun _ => True) :=
  ⟨ordinary_op_dichotomy_of_literal_normal literalNormalThreshold_op P j hj,
    ordinary_sym_dichotomy_of_literal_normal literalNormalThreshold_sym P j hj⟩

end Ordinary
end ExpectationGap.Theorem

#print axioms ExpectationGap.Theorem.normal
#print axioms ExpectationGap.Theorem.ordinary
