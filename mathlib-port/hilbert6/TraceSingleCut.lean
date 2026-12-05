import FoldExpectation
noncomputable section
open ContinuousLinearMap
open scoped ComplexOrder
namespace Candidate2SingleProjective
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
        IsExpectation (cornerInclusion N P j t ht) E ∧ NormalMap (corner N (j t) (ht.map j)) (corner P t ht) E := by
  let W := D.W
  let t := embedding P W.p W.hp D.c
  let ht := D.hc.map (embedding P W.p W.hp)

  have ht0 : t ≠ 0 := by
    intro hz
    apply D.spec.1
    apply embedding_injective P W.p W.hp
    exact hz.trans (map_zero _).symm
  refine ⟨t,ht,ht0,?_⟩
  let e := embedding P W.p W.hp
  have hk (a) : e (compression P W.p W.hp a) = e 1 * a * e 1 := by
    exact (embedding_compression P W.p W.hp a).trans
      (congrArg (fun q : P.toStarSubalgebra => q * a * q) (embedding_unit P W.p W.hp).symm)
  exact fold_expectation N P W.geometricCorner j e (embedding_injective P W.p W.hp)
    (continuous_corner_embedding P W.p W.hp) (compression P W.p W.hp) hk D.c D.hc
    (W.nestedInclusion D.c D.hc) (W.embedding_nestedInclusion D.c D.hc)
    D.exists_nested_normal_expectation
end Candidate2SingleProjective
#print axioms Candidate2SingleProjective.exists_single_normal_expectation
