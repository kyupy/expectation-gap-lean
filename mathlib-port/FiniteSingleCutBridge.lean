import FiniteBranchSingleCut
import MixedLocalSubcuts

/-! Pack the finite theorem along its definitional actual corner inclusion,
before specializing either Hilbert space to a further projection range. -/
noncomputable section
namespace ExpectationGap.FiniteSingleCutBridge
open Candidate2FiniteBranch ConcreteVectorState Statement MixedLocalSubcuts
open scoped ComplexOrder Topology
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem some_expected (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (i : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hi : Function.Injective i) (hin : NormalMap P N i)
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a)) (hu : τ 1 = 1)
    (hn : Candidate2ConcreteNormalJordan.IsUltraweak P τ) (hd : symDefect i T < 2) : SomeExpected N P i :=
  exists_single_normal_expectation_of_normal_symDefect N P i hi hin T hT hTN τ hτ hu hn hd
end ExpectationGap.FiniteSingleCutBridge
