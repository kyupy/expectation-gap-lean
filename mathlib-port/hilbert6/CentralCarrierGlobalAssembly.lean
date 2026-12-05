import CentralCarrierAmplification
import CentralProjectionSupportLift

/-! # A global normal expectation from local expected corners
In every nonzero central residual, the available corner may be noncentral.
Amplify along its concrete central carrier; then the maximal-family gluing
theorem applies. In particular no sigma-finiteness is imposed on the join. -/

noncomputable section
set_option Elab.async false
namespace ExpectationGap.CarrierGlobalAssembly

open Candidate2AlgebraCorner Candidate2FiniteBranch CentralProjectionAssembly
open CarrierAmplification CarrierLift CentralSupport ConcreteVectorState Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def Expected (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (p : P.toStarSubalgebra) (hp : IsStarProjection p) : Prop :=
  ∃ E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra,
    IsExpectation (inducedCorner M P j p hp) E ∧ NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E

private theorem expected_carrier
    (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
    (hj : NormalMap P M j) (p : P.toStarSubalgebra) (hp : IsStarProjection p) (h : Expected M P j p hp) :
    Expected M P j (carrierElement P p) (carrierElement_projection P p) :=
  exists_central_carrier_expectation M P j hj p hp h.choose h.choose_spec.1 h.choose_spec.2

private theorem supported_witness
    (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
    (e : P.toStarSubalgebra) (he : IsStarProjection e) (hc : ∀ a, e*a=a*e) (h : Expected M P j e he) :
    Nonempty (SupportedExpectation M P j e) :=
  supported_of_central_corner M P j e he hc h.choose h.choose_spec.1 h.choose_spec.2

private def Below (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (z : P.toStarSubalgebra) : Prop :=
  ∃ p : P.toStarSubalgebra, ∃ hp : IsStarProjection p, p ≠ 0 ∧ z*p=p ∧ Expected M P j p hp

private theorem choose_supported
    (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
    (hj : NormalMap P M j) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hzc : z.val ∈ P.commutant)
    (h : Below M P j z) :
    ∃ e : P.toStarSubalgebra, z*e=e ∧ e ≠ 0 ∧ IsStarProjection e ∧ e.val ∈ P.commutant ∧
      Nonempty (SupportedExpectation M P j e) := by
  let p := h.choose
  let hp : IsStarProjection p := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  have hcp := expected_carrier M P j hj p hp hs.2.2
  exact ⟨carrierElement P p, Subtype.ext (carrier_le_central_projection P (hz.map P.toStarSubalgebra.subtype) hzc
    (congrArg Subtype.val hs.2.1)), carrierElement_ne_zero P hs.1, carrierElement_projection P p,
    (carrier_mem_central P p.property).2, supported_witness M P j (carrierElement P p) (carrierElement_projection P p)
      (fun a => (carrierElement_central P p a).eq) hcp⟩

/-- Every nonzero central residual containing any nonzero normally
expected corner implies a single normal CP bimodule retraction on all of M. -/
theorem exists_normal_expectation_of_local_corners
    (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : NormalMap P M j)
    (hloc : ∀ z : P.toStarSubalgebra, IsStarProjection z → z ≠ 0 → z.val ∈ P.commutant →
      ∃ p : P.toStarSubalgebra, ∃ hp : IsStarProjection p, p ≠ 0 ∧ z*p = p ∧
        ∃ E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra,
          IsExpectation (inducedCorner M P j p hp) E ∧ NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E) :
    ∃ F : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra, IsExpectation j F ∧ NormalMap M P F :=
  exists_normal_expectation_of_local M P j hj (fun z hz hz0 hzc =>
    choose_supported M P j hj z hz hzc (hloc z hz hz0 hzc))

end ExpectationGap.CarrierGlobalAssembly
#print axioms ExpectationGap.CarrierGlobalAssembly.exists_normal_expectation_of_local_corners
