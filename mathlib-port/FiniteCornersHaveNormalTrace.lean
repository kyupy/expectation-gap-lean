import ProjectionCornerCases
import ConcreteNormalJordan

/-! The concrete finite trace existence premise used by mixed corner assembly. -/
noncomputable section
open ContinuousLinearMap
open scoped Topology ComplexOrder
namespace ExpectationGap.MixedCornerExpectation
open Candidate2AlgebraCorner InfiniteProjectionCorner SigmaFiniteProjectionCorner
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact remaining finite type input: a geometrically finite cut with
a faithful normal state has *some* normal tracial state. No
faithfulness of the tracial state is required by the finite argument. -/
def FiniteCornersHaveNormalTrace (P : VonNeumannAlgebra H) : Prop :=
  ∀ (q : P.toStarSubalgebra) (hq : IsStarProjection q), IsFinite P q.val →
    HasFaithfulNormalState (corner P q hq) →
    ∃ τ : (corner P q hq).toStarSubalgebra →P[ℂ] ℂ, (∀ a b, τ (a * b) = τ (b * a)) ∧
      τ 1 = 1 ∧ Candidate2ConcreteNormalJordan.IsUltraweak (corner P q hq) τ

end ExpectationGap.MixedCornerExpectation
