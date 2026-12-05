import TraceCornerFoldingAPI
import TraceSingleCut
noncomputable section
open ContinuousLinearMap
open scoped ComplexOrder
namespace Candidate2FlattenedCorner
open Candidate2AlgebraCorner Candidate2CornerFixed Candidate2FiniteBranch ExpectationGap.Statement
open ExpectationGap.ConcreteVectorState
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 1600000 in
/-- A trace packet yields a nonzero projection of the original algebra P
and a normal conditional expectation onto its single corner. -/
theorem exists_single_normal_expectation
    {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra K}
    {j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra}
    (D : LinkedTraceWitness N P j) :
    ∃ t : P.toStarSubalgebra, ∃ ht : IsStarProjection t, t ≠ 0 ∧
      ∃ E : (corner N (j t) (ht.map j)).toStarSubalgebra →L[ℂ] (corner P t ht).toStarSubalgebra,
        IsExpectation (cornerInclusion N P j t ht) E ∧ NormalMap (corner N (j t) (ht.map j)) (corner P t ht) E :=
  Candidate2SingleProjective.exists_single_normal_expectation (N := N) (P := P) (j := j) D

end Candidate2FlattenedCorner
#print axioms Candidate2FlattenedCorner.exists_single_normal_expectation
