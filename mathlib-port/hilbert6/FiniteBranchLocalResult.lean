import MathlibGNSFixedModel
import FiniteBranchSymmetryTrace
import FiniteBranchCornerExpectation

/-! # The finite normal regime yields an actual expected nonzero corner

No modular datum, correspondence or expected corner is supplied in the
hypotheses. The larger and smaller corners and the inclusion between them
are the ones constructed from the very same tracial packet.
-/
noncomputable section
open scoped ComplexOrder
set_option maxHeartbeats 1500000
namespace Candidate2FiniteBranch
open ExpectationGap.ConcreteVectorState Candidate2FiniteTester
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A normal unital tester of defect strictly less than two and a normal
tracial state produce a nonzero nested corner with a normal expectation. -/
theorem exists_nested_normal_expectation_of_normal_opDefect
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j)
    (hjN : NormalMap P N j) (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : ExpectationGap.Statement.boundedUnital T) (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.opDefect j hj T < 2) :
    ∃ D : LinkedTraceWitness N P j,
      D.c ≠ 0 ∧ D.W.liftCut D.c ≠ 0 ∧
      ∃ E : (D.W.ambientCorner D.c D.hc).toStarSubalgebra →L[ℂ]
          (D.W.nestedCorner D.c D.hc).toStarSubalgebra,
        ExpectationGap.Statement.IsExpectation (D.W.nestedInclusion D.c D.hc) E ∧
          NormalMap (D.W.ambientCorner D.c D.hc) (D.W.nestedCorner D.c D.hc) E := by
  have h : Nonempty (LinkedTraceWitness N P j) := linkedTrace_of_normal_opDefect N P j hj hjN T hT hTnormal τ hτ hτ1 hτnorm
    hδ (Candidate2MathlibGNS.fixedStateModels N P j)
  let D := Classical.choice h
  exact ⟨D, D.spec.1, D.spec.2.2.1, D.exists_nested_normal_expectation⟩

/-- A normal unital tester of defect strictly less than two and a normal
tracial state produce a nonzero nested corner with a normal expectation. -/
theorem exists_nested_normal_expectation_of_normal_symDefect
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j)
    (hjN : NormalMap P N j) (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : ExpectationGap.Statement.boundedUnital T) (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.symDefect j T < 2) :
    ∃ D : LinkedTraceWitness N P j,
      D.c ≠ 0 ∧ D.W.liftCut D.c ≠ 0 ∧
      ∃ E : (D.W.ambientCorner D.c D.hc).toStarSubalgebra →L[ℂ]
          (D.W.nestedCorner D.c D.hc).toStarSubalgebra,
        ExpectationGap.Statement.IsExpectation (D.W.nestedInclusion D.c D.hc) E ∧
          NormalMap (D.W.ambientCorner D.c D.hc) (D.W.nestedCorner D.c D.hc) E := by
  have h : Nonempty (LinkedTraceWitness N P j) := linkedTrace_of_normal_symDefect N P j hj hjN T hT hTnormal τ hτ hτ1 hτnorm
    hδ (Candidate2MathlibGNS.fixedStateModels N P j)
  let D := Classical.choice h
  exact ⟨D, D.spec.1, D.spec.2.2.1, D.exists_nested_normal_expectation⟩

end Candidate2FiniteBranch
#print axioms Candidate2FiniteBranch.exists_nested_normal_expectation_of_normal_opDefect
#print axioms Candidate2FiniteBranch.exists_nested_normal_expectation_of_normal_symDefect
