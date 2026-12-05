import FiniteBranchLocalResult
import FlattenedTraceCorner

/-! # The finite normal regime yields an actual expected nonzero corner

No modular datum, correspondence or expected corner is supplied in the
hypotheses. The larger and smaller corners and the inclusion between them
are the ones constructed from the very same tracial packet.
-/
noncomputable section
set_option maxHeartbeats 1000000
open scoped ComplexOrder
namespace Candidate2FiniteBranch
open ExpectationGap.ConcreteVectorState Candidate2FiniteTester
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- In ordinary single-corner notation, a normal tester below threshold and a
normal tracial state force a nonzero expected concrete cut. -/
theorem exists_single_normal_expectation_of_normal_opDefect
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j)
    (hjN : NormalMap P N j) (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : ExpectationGap.Statement.boundedUnital T) (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.opDefect j hj T < 2) :
    ∃ t : P.toStarSubalgebra, ∃ ht : IsStarProjection t, t ≠ 0 ∧
      ∃ E : (Candidate2AlgebraCorner.corner N (j t) (ht.map j)).toStarSubalgebra →L[ℂ]
          (Candidate2AlgebraCorner.corner P t ht).toStarSubalgebra,
        ExpectationGap.Statement.IsExpectation (Candidate2FlattenedCorner.cornerInclusion N P j t ht) E ∧
          NormalMap (Candidate2AlgebraCorner.corner N (j t) (ht.map j)) (Candidate2AlgebraCorner.corner P t ht) E := by
  have h : Nonempty (LinkedTraceWitness N P j) := linkedTrace_of_normal_opDefect N P j hj hjN T hT hTnormal τ hτ hτ1 hτnorm
    hδ (Candidate2MathlibGNS.fixedStateModels N P j)
  exact Candidate2FlattenedCorner.exists_single_normal_expectation (N := N) (P := P) (j := j) (Classical.choice h)

/-- In ordinary single-corner notation, a normal tester below threshold and a
normal tracial state force a nonzero expected concrete cut. -/
theorem exists_single_normal_expectation_of_normal_symDefect
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j)
    (hjN : NormalMap P N j) (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : ExpectationGap.Statement.boundedUnital T) (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.symDefect j T < 2) :
    ∃ t : P.toStarSubalgebra, ∃ ht : IsStarProjection t, t ≠ 0 ∧
      ∃ E : (Candidate2AlgebraCorner.corner N (j t) (ht.map j)).toStarSubalgebra →L[ℂ]
          (Candidate2AlgebraCorner.corner P t ht).toStarSubalgebra,
        ExpectationGap.Statement.IsExpectation (Candidate2FlattenedCorner.cornerInclusion N P j t ht) E ∧
          NormalMap (Candidate2AlgebraCorner.corner N (j t) (ht.map j)) (Candidate2AlgebraCorner.corner P t ht) E := by
  have h : Nonempty (LinkedTraceWitness N P j) := linkedTrace_of_normal_symDefect N P j hj hjN T hT hTnormal τ hτ hτ1 hτnorm
    hδ (Candidate2MathlibGNS.fixedStateModels N P j)
  exact Candidate2FlattenedCorner.exists_single_normal_expectation (N := N) (P := P) (j := j) (Classical.choice h)

end Candidate2FiniteBranch
#print axioms Candidate2FiniteBranch.exists_single_normal_expectation_of_normal_opDefect
#print axioms Candidate2FiniteBranch.exists_single_normal_expectation_of_normal_symDefect
