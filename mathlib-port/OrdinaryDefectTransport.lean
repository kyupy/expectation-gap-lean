import OrdinaryScalarExtension
import WOTCompact

/-! A bound on a represented unit ball passes to its normal extension.
This is used for the defect map (the difference of the lifted tester
and compression), not for the tester's norm in isolation. -/

noncomputable section
open Filter Set
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinaryDefectTransport
open ExpectationGap.OrdinaryScalarExtension ExpectationGap.ConcreteVectorState
open ExpectationGap.DecreasingEffects
attribute [local instance] cstarAlgebra

variable {A : Type*} [CStarAlgebra A]
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 800000 in
theorem opNorm_le_of_represented_bound (S : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (π : A →⋆ₐ[ℂ] S.toStarSubalgebra) (hD : WOTBallDense S π)
    (F : S.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hF : Continuous[ultraweakTopology S, ultraweakTopology P]
      (fun a : WOTCarrier S => normToWOT P (F (wotToNorm S a))))
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ a : A, ‖a‖ ≤ 1 → ‖F (π a)‖ ≤ d) :
    ‖F‖ ≤ d := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
  intro x hx
  let T := normToWOT S x
  let B := representedUnitBall S π
  have hcl : T ∈ closure B := hD x hx.le
  have : (𝓝[B] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hmem : ∀ᶠ Y : WOTCarrier S in 𝓝[B] T, Y ∈ B := self_mem_nhdsWithin
  have hwot : Tendsto (id : WOTCarrier S → WOTCarrier S) (𝓝[B] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnorm : ∀ᶠ Y : WOTCarrier S in 𝓝[B] T, ‖Y.val.toCLM‖ ≤ (1 : ℝ) := hmem.mono fun Y hY => by
    obtain ⟨a, rfl⟩ := hY
    change ‖π a.val‖ ≤ 1
    exact (NonUnitalStarAlgHom.norm_apply_le π a.val).trans a.property
  have hu := tendsto_ultraweak_of_wot_of_bounded S hwot hnorm
  have hfW : Continuous[ultraweakTopology S, inferInstance]
      (fun a : WOTCarrier S => (normToWOT P (F (wotToNorm S a))).val) :=
    @Continuous.comp _ _ _ (ultraweakTopology S) (ultraweakTopology P) inferInstance _ _
      (continuous_ultraweak_to_ambient_wot P) hF
  have hv := (@Continuous.tendsto _ _ (ultraweakTopology S) inferInstance _ hfW T).comp hu
  have hh : ∀ᶠ Y : WOTCarrier S in 𝓝[B] T,
      (normToWOT P (F (wotToNorm S Y))).val ∈ {z : K →WOT[ℂ] K | ‖z.toCLM‖ ≤ d} :=
    hmem.mono fun Y hY => by
      obtain ⟨a, rfl⟩ := hY
      exact h a.val a.property
  have hhx := (ExpectationGapWOT.isCompact_opNorm_le (𝕜 := ℂ) (E := K) (H := K) d).isClosed.mem_of_tendsto hv hh
  exact hhx

end ExpectationGap.OrdinaryDefectTransport
