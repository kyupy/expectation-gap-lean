import OrdinaryScalarExtension
import WOTCompact

/-!
# Selfadjoint unit balls in represented WOT closures

Bounded Kaplansky density on the complex ball gives density on the
selfadjoint ball by WOT-continuously taking the Hermitian part of the
*elements*. This transfers a pointwise error estimate only on those
selfadjoint contractions. In particular, it is not a complex operator
norm estimate.
-/

noncomputable section
open Filter Set
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinarySelfAdjointDensity

open ConcreteVectorState DecreasingEffects OrdinaryScalarExtension

variable {A H K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra

/-- The represented selfadjoint contractions with the actual inherited WOT. -/
def representedSelfAdjointBall (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) : Set (WOTCarrier M) :=
  range fun a : {a : A // IsSelfAdjoint a ∧ ‖a‖ ≤ 1} => normToWOT M (π a.val)

private def halfSum {B : Type*} [CStarAlgebra B] (a : B) : B :=
  (2 : ℂ)⁻¹ • (a + star a)

private theorem halfSum_selfAdjoint {B : Type*} [CStarAlgebra B] (a : B) :
    IsSelfAdjoint (halfSum a) := by
  change star ((2 : ℂ)⁻¹ • (a + star a)) = (2 : ℂ)⁻¹ • (a + star a)
  simp [star_smul, add_comm]

private theorem norm_halfSum_le {B : Type*} [CStarAlgebra B] (a : B) : ‖halfSum a‖ ≤ ‖a‖ := by
  rw [halfSum, norm_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  have h := norm_add_le a (star a)
  rw [norm_star] at h
  linarith

private theorem halfSum_fixed {B : Type*} [CStarAlgebra B] {a : B} (ha : IsSelfAdjoint a) :
    halfSum a = a := by
  rw [halfSum, ha.star_eq, ← two_smul ℂ a, ← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- No new density premise is needed for selfadjoint contractions. -/
theorem mem_closure_representedSelfAdjointBall (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hD : WOTBallDense M π)
    {x : M.toStarSubalgebra} (hx : IsSelfAdjoint x) (hx1 : ‖x‖ ≤ 1) :
    normToWOT M x ∈ closure (representedSelfAdjointBall M π) := by
  let f (u : WOTCarrier M) := normToWOT M (halfSum (wotToNorm M u))
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun u : WOTCarrier M => (2 : ℂ)⁻¹ • (u.val + star u.val))
    have hval : Continuous (fun u : WOTCarrier M => u.val) := continuous_subtype_val
    exact (hval.add hval.star).const_smul ((2 : ℂ)⁻¹)
  have hfix : f (normToWOT M x) = normToWOT M x := congrArg (normToWOT M) (halfSum_fixed hx)
  rw [← hfix]
  apply closure_mono _ (image_closure_subset_closure_image hf (mem_image_of_mem f (hD x hx1)))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨⟨halfSum a.val, halfSum_selfAdjoint _, (norm_halfSum_le _).trans a.property⟩, ?_⟩
  change normToWOT M (π ((2 : ℂ)⁻¹ • (a.val + star a.val))) =
    normToWOT M ((2 : ℂ)⁻¹ • (π a.val + star (π a.val)))
  simp only [map_smul, map_add, map_star]

set_option maxHeartbeats 700000 in
/-- Two normal maps which are close on the represented selfadjoint ball
are just as close on the entire selfadjoint ball. Neither map need be
star-preserving. No conclusion is asserted on non-selfadjoint inputs. -/
theorem norm_sub_le_of_represented_selfAdjoint (M : VonNeumannAlgebra H)
    (P : VonNeumannAlgebra K) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hD : WOTBallDense M π)
    (F G : M.toStarSubalgebra → P.toStarSubalgebra)
    (hF : Continuous[ultraweakTopology M, ultraweakTopology P]
      (fun a : WOTCarrier M => normToWOT P (F (wotToNorm M a))))
    (hG : Continuous[ultraweakTopology M, ultraweakTopology P]
      (fun a : WOTCarrier M => normToWOT P (G (wotToNorm M a))))
    {d : ℝ} (hb : ∀ a : A, IsSelfAdjoint a → ‖a‖ ≤ 1 → ‖F (π a) - G (π a)‖ ≤ d)
    {x : M.toStarSubalgebra} (hx : IsSelfAdjoint x) (hx1 : ‖x‖ ≤ 1) :
    ‖F x - G x‖ ≤ d := by
  let t := normToWOT M x
  let B := representedSelfAdjointBall M π
  have hcl : t ∈ closure B := mem_closure_representedSelfAdjointBall M π hD hx hx1
  have : (𝓝[B] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hmem : ∀ᶠ Y : WOTCarrier M in 𝓝[B] t, Y ∈ B := self_mem_nhdsWithin
  have hwot : Tendsto (id : WOTCarrier M → WOTCarrier M) (𝓝[B] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnorm : ∀ᶠ Y : WOTCarrier M in 𝓝[B] t, ‖Y.val.toCLM‖ ≤ (1 : ℝ) := hmem.mono fun Y hY => by
    obtain ⟨a, rfl⟩ := hY
    change ‖π a.val‖ ≤ 1
    exact (NonUnitalStarAlgHom.norm_apply_le π a.val).trans a.property.2
  have hu := tendsto_ultraweak_of_wot_of_bounded M hwot hnorm
  let g (Y : WOTCarrier M) : K →WOT[ℂ] K :=
    (normToWOT P (F (wotToNorm M Y))).val - (normToWOT P (G (wotToNorm M Y))).val
  have hg : Continuous[ultraweakTopology M, inferInstance] g := by
    let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
    exact (@Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) inferInstance _ _
      (continuous_ultraweak_to_ambient_wot P) hF).sub
      (@Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) inferInstance _ _
        (continuous_ultraweak_to_ambient_wot P) hG)
  have hv := (@Continuous.tendsto _ _ (ultraweakTopology M) inferInstance _ hg t).comp hu
  have hh : ∀ᶠ Y : WOTCarrier M in 𝓝[B] t, g Y ∈ {z : K →WOT[ℂ] K | ‖z.toCLM‖ ≤ d} :=
    hmem.mono fun Y hY => by
      obtain ⟨a, rfl⟩ := hY
      exact hb a.val a.property.1 a.property.2
  exact (ExpectationGapWOT.isCompact_opNorm_le (𝕜 := ℂ) (E := K) (H := K) d).isClosed.mem_of_tendsto hv hh

end ExpectationGap.OrdinarySelfAdjointDensity
