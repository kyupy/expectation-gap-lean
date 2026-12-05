import CornerFixedVectorExtension
import TracialGNSBimodule
import TracialGNSCompression

/-!
# A normal expected corner from a tracial standard model

The dependencies `CornerFixedVectorExtension`,
`TracialGNSBimodule`, and `TracialGNSCompression` use only Mathlib.
The middle one lives in this directory alongside the Hilbert6
adapters. The source action is a normal star representation, not
necessarily the defining representation of the source algebra.

Given a concrete tracial standard model for the target and a central
vector with the matching coefficient, the tracial orbit isometry
and operator compression give an actual normal conditional expectation.
The construction of a matching faithful normal tracial standard model for
a support corner, transport back by its normal inverse, and amplification
to the ambient central carrier are separate steps.
-/

noncomputable section

open ContinuousLinearMap MulOpposite
open scoped Topology InnerProduct InnerProductSpace

namespace Candidate2CornerExpectation

open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations
open Candidate2TracialGNS Candidate2TracialCompression Candidate2CornerFixed

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

local notation "𝓑(" H ")" => (H →L[ℂ] H)

variable {H K J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- Normality of a representation expressed using the exact concrete
square-summable vector tests. -/
def NormalRepresentation (N : VonNeumannAlgebra H) (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) :
    Prop :=
  ∀ x y : SquareSummableVectors J, Continuous[ultraweakTopology N, inferInstance]
    (fun a : WOTCarrier N => ∑' n, ⟪y.val n, L (wotToNorm N a) (x.val n)⟫_ℂ)

private def singletonFamily (ξ : J) : SquareSummableVectors J :=
  ⟨fun n => if n = 0 then ξ else 0,
    summable_of_ne_finset_zero (s := {0}) fun n hn => by
      have he : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
      simp [he]⟩

theorem normalCoefficient_of_normalRepresentation (N : VonNeumannAlgebra H)
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (hL : NormalRepresentation N L) (ξ : J) :
    NormalCoefficient N L ξ := by
  have he (a : WOTCarrier N) :
      (∑' n, ⟪(singletonFamily ξ).val n, L (wotToNorm N a) ((singletonFamily ξ).val n)⟫_ℂ) =
        functional L ξ (wotToNorm N a) := by
    rw [tsum_eq_single 0]
    · simp [singletonFamily]
    · intro n hn
      simp [singletonFamily, hn]
  have h := hL (singletonFamily ξ) (singletonFamily ξ)
  change Continuous[ultraweakTopology N, inferInstance]
    (fun a : WOTCarrier N => functional L ξ (wotToNorm N a))
  simpa only [he] using h

private def representationCLM (N : VonNeumannAlgebra H) (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) :
    N.toStarSubalgebra →L[ℂ] 𝓑(J) :=
  L.toAlgHom.toLinearMap.mkContinuous 1 fun a => by
    change ‖L a‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le L a

set_option maxHeartbeats 400000 in
/-- A central vector on a specified tracial standard model gives a
completely positive normal bimodule retraction for the modeled inclusion. -/
theorem exists_normal_expectation_of_tracial_model
    (N : VonNeumannAlgebra H) (M : VonNeumannAlgebra K)
    (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (Ω : K) (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω)
    (hcycR : DenseRange fun a : M.commutant.toStarSubalgebra => a.val Ω)
    (hτ : IsTracialVector M Ω)
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (R : M.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(J))
    (ξ : J) (hnormal : NormalRepresentation N L)
    (hcomm : ∀ a b, Commute (L a) (R b)) (hcentral : CentralVector j L R ξ)
    (hstate : ∀ b : M.toStarSubalgebra, functional L ξ (j b) = ⟪Ω, b.val Ω⟫_ℂ) :
    ∃ E : N.toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j E ∧
      Continuous[ultraweakTopology N, ultraweakTopology M]
        (fun a : WOTCarrier N => normToWOT M (E (wotToNorm N a))) := by
  let W := traceConjugation M Ω hcyc hτ
  have hW := traceConjugation_core M Ω hcyc hτ
  have hWinv := traceConjugation_inv M Ω hcyc hτ
  let R₀ := tracialRight W M
  have hR₀ := tracialRight_adjoint W M hWinv
  have hRange := range_tracialRight_eq_commutant W M Ω hcyc hcycR hWinv hW
  let ρ := fun a : M.toStarSubalgebra => R (op a)
  have hρ (a : M.toStarSubalgebra) : ρ (star a) = (ρ a).adjoint := by
    rw [← star_eq_adjoint]
    exact map_star R (op a)
  obtain ⟨V, -, -, hL, hR⟩ := exists_central_vector_isometry M Ω hcyc (L.comp j) ξ R₀ ρ
    hstate (tracialRight_core W M Ω hW) (fun a b => hcomm (j a) (op b)) (fun a => (hcentral a).symm)
  let U := V.toContinuousLinearMap
  have hmem (a : N.toStarSubalgebra) : U.adjoint.comp ((L a).comp U) ∈ M :=
    compress_mem_left M U (L a) R₀ ρ hRange hR₀ hρ hR (fun b => hcomm a (op b))
  let E : N.toStarSubalgebra →L[ℂ] M.toStarSubalgebra :=
    ((compress U).comp (representationCLM N L)).codRestrict M.toStarSubalgebra.toSubalgebra.toSubmodule
      hmem
  have hfix (a : M.toStarSubalgebra) : E (j a) = a := by
    apply Subtype.ext
    change U.adjoint.comp ((L (j a)).comp U) = a.val
    have ha : U.comp a.val = (L (j a)).comp U := hL a
    rw [← ha]
    change (U.adjoint.comp U).comp a.val = a.val
    rw [V.adjoint_comp_self]
    rfl
  have hL' (a : M.toStarSubalgebra) (b : N.toStarSubalgebra) : E (j a * b) = a * E b := by
    have ha : U.comp (star a.val) = (L (j (star a))).comp U := hL (star a)
    rw [map_star, map_star] at ha
    apply Subtype.ext
    change compress U (L (j a * b)) = a.val * compress U (L b)
    rw [map_mul, compress_mul_left U ha.symm]
  have hR' (a : M.toStarSubalgebra) (b : N.toStarSubalgebra) : E (b * j a) = E b * a := by
    have ha : U.comp a.val = (L (j a)).comp U := hL a
    apply Subtype.ext
    change compress U (L (b * j a)) = compress U (L b) * a.val
    rw [map_mul, compress_mul_right U ha.symm]
  have hpos (a : N.toStarSubalgebra) (ha : 0 ≤ a) : 0 ≤ E a := by
    change 0 ≤ compress U (L a)
    exact compress_nonneg U (by simpa only [map_zero] using OrderHomClass.mono L ha)
  refine ⟨E, ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule j E hpos hL' hR',
    hfix, hL', hR'⟩, ?_⟩
  let : TopologicalSpace (WOTCarrier N) := ultraweakTopology N
  apply (continuous_ultraweak_rng_iff M).mpr
  intro x y
  have hh : ultraweakCoeff M x y ∘ (fun a : WOTCarrier N => normToWOT M (E (wotToNorm N a))) =
      (fun a : WOTCarrier N =>
        ∑' n, ⟪(mapSquareSummable U y).val n,
          L (wotToNorm N a) ((mapSquareSummable U x).val n)⟫_ℂ) := by
    funext a
    change (∑' n, ⟪y.val n, U.adjoint (L (wotToNorm N a) (U (x.val n)))⟫_ℂ) =
      ∑' n, ⟪U (y.val n), L (wotToNorm N a) (U (x.val n))⟫_ℂ
    simp only [adjoint_inner_right]
  rw [hh]
  exact hnormal (mapSquareSummable U x) (mapSquareSummable U y)


section Transport

variable (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (M : VonNeumannAlgebra J)

/-- Transport an expectation in a faithful tracial GNS representation
back to the original range when the inverse identification is normal. -/
theorem transport_normal_expectation_of_normal_inverse
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (e : P.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hInv : Continuous[ultraweakTopology M, ultraweakTopology P]
      (fun a : WOTCarrier M => normToWOT P (e.symm (wotToNorm M a))))
    (E : N.toStarSubalgebra →L[ℂ] M.toStarSubalgebra)
    (hE : ExpectationGap.Statement.IsExpectation (j.comp e.symm.toStarAlgHom) E)
    (hEN : Continuous[ultraweakTopology N, ultraweakTopology M]
      (fun a : WOTCarrier N => normToWOT M (E (wotToNorm N a)))) :
    ∃ T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j T ∧
      Continuous[ultraweakTopology N, ultraweakTopology P]
        (fun a : WOTCarrier N => normToWOT P (T (wotToNorm N a))) := by
  let j' := j.comp e.symm.toStarAlgHom
  let EInv := ExpectationGap.Statement.boundedInclusion e.symm.toStarAlgHom e.symm.injective
  let T := EInv.comp E
  have hT (a : N.toStarSubalgebra) : T a = e.symm (E a) := rfl
  have hj' (a : P.toStarSubalgebra) : j' (e a) = j a := by
    change j (e.symm (e a)) = _
    rw [e.symm_apply_apply]
  obtain ⟨hCP, hfix, hL, hR⟩ := hE
  have hTf (a : P.toStarSubalgebra) : T (j a) = a := by
    rw [hT, ← hj' a, hfix, e.symm_apply_apply]
  have hTL (a : P.toStarSubalgebra) (b : N.toStarSubalgebra) : T (j a * b) = a * T b := by
    rw [hT, ← hj' a, hL, map_mul, e.symm_apply_apply, hT]
  have hTR (a : P.toStarSubalgebra) (b : N.toStarSubalgebra) : T (b * j a) = T b * a := by
    rw [hT, ← hj' a, hR, map_mul, e.symm_apply_apply, hT]
  have hpos (a : N.toStarSubalgebra) (ha : 0 ≤ a) : 0 ≤ T a := by
    obtain ⟨F, hF⟩ := hCP
    have hFE : F a = E a := congrArg (fun m : N.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra => m a) hF
    change 0 ≤ e.symm.toStarAlgHom (E a)
    rw [← hFE]
    have hFa : 0 ≤ F a := by simpa only [map_zero] using OrderHomClass.mono F ha
    simpa only [map_zero] using OrderHomClass.mono e.symm.toStarAlgHom hFa
  exact ⟨T, ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule j T hpos hTL hTR,
    hTf, hTL, hTR⟩, @Continuous.comp _ _ _ (ultraweakTopology N)
      (ultraweakTopology M) (ultraweakTopology P) _ _ hInv hEN⟩

end Transport

end Candidate2CornerExpectation
