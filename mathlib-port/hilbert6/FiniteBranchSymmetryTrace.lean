import FiniteBranchAssembly
import SpectralEffectDensity

/-! # The finite normal regime yields an actual expected nonzero corner

No modular datum, correspondence or expected corner is supplied in the
hypotheses. The larger and smaller corners and the inclusion between them
are the ones constructed from the very same tracial packet.
-/
noncomputable section
open scoped ComplexOrder
namespace Candidate2FiniteBranch
open ExpectationGap.ConcreteVectorState Candidate2FiniteTester
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The symmetry-only threshold already gives the same linked trace packet,
using spectral effect density rather than the norm of the full defect map. -/
theorem linkedTrace_of_normal_symDefect
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j)
    (hjN : NormalMap P N j) (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : ExpectationGap.Statement.boundedUnital T) (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.symDefect j T < 2) (hmodel : HasFixedStateModels N P j) :
    Nonempty (LinkedTraceWitness N P j) := by
  let D : TestData N P :=
    ⟨j, Candidate2Hermitian.hermitianPart T, Candidate2Hermitian.hermitianPart_map_star T,
      ExpectationGap.UltraweakOperations.continuous_ultraweak_hermitianPart N P T hTnormal, τ, hτ, hτ1, hτnorm⟩
  have hh : ExpectationGap.Statement.symDefect j T / 2 < 1 := by linarith
  obtain ⟨W⟩ := centralCorner_of_floor D hmodel hh (Candidate2Spectral.concrete_effect_floor_of_symDefect P j hj T hT)
  exact linkedTrace_of_centralCorner W hj hjN

end Candidate2FiniteBranch
#print axioms Candidate2FiniteBranch.linkedTrace_of_normal_symDefect
