import PositiveGraphAntiIntertwiner
import ModularKMSGraphTransfer

/-! Positivity forces the negative sign sector of the relative graph map to vanish. -/
open Set
open scoped Topology InnerProductSpace
open Hilbert6.Modular Hilbert6.Spectral.Unbounded
namespace ExpectationGap.ModularSignedGraphFixed
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem fixed_of_signed_graph (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (hpos : spectralMeasure hS (Iic 0) = 0) (T : F →ₗ.[ℂ] F) (hT : IsPositive T)
    (W : E →L[ℂ] F) (V : F →L[ℂ] F) (hV : Function.Involutive V)
    (hcomm : ∀ p ∈ T.graph, (V p.1, V p.2) ∈ T.graph)
    (hK : ∀ p ∈ S.graph, (V (W p.1), W p.2) ∈ T.graph) : V.comp W = W := by
  let L := W - V.comp W
  have hL : L = 0 := by
    apply PositiveGraphAntiIntertwiner.anti_intertwiner_zero S hS hpos T hT
    intro p hp
    have hk := hK p hp
    have hk' := hcomm _ hk
    change (V (V (W p.1)), V (W p.2)) ∈ T.graph at hk'
    rw [hV] at hk'
    change (W p.1 - V (W p.1), -(W p.2 - V (W p.2))) ∈ T.graph
    rw [neg_sub]
    exact T.graph.sub_mem hk' hk
  exact (sub_eq_zero.mp hL).symm

/-- A bona fide scalar KMS transfer between represented standard pairs now forces
the actual intertwiner to be fixed. No signed resolvents are required as hypotheses. -/
theorem fixed_of_relative_KMS {P : Set (E →L[ℂ] E)} {Ω : E}
    (hP : IsVonNeumannSet P) (hΩ : IsCyclicSeparatingVector P Ω)
    (C : E ≃ₗᵢ⋆[ℂ] E) (hC : ∀ x, C (C x) = x)
    {M : Set (F →L[ℂ] F)} {ξ : F}
    (hM : IsVonNeumannSet M) (hξ : IsCyclicSeparatingVector M ξ)
    (J : F ≃ₗᵢ⋆[ℂ] F) (hJ : ∀ x, J (J x) = x) (W : E →L[ℂ] F) (V : F →L[ℂ] F)
    (j k : (E →L[ℂ] E) → (F →L[ℂ] F))
    (hk : ∀ p ∈ P, k p ∈ M)
    (hjW : ∀ p ∈ P, W (p Ω) = j p ξ)
    (hkV : ∀ p ∈ P, V (j p ξ) = k p ξ)
    (hV : Function.Involutive V)
    (hcomm : ∀ p ∈ (modularOperator M ξ J).graph,
      (V p.1, V p.2) ∈ (modularOperator M ξ J).graph)
    (hRel : ∀ b ∈ P, ∀ c ∈ P, (∀ z ∈ P, ⟪Ω, (b*z) Ω⟫_ℂ = ⟪Ω, (z*c) Ω⟫_ℂ) →
      ∀ z ∈ M, ⟪ξ, (k b*z) ξ⟫_ℂ = ⟪ξ, (z*j c) ξ⟫_ℂ) : V.comp W = W :=
  fixed_of_signed_graph _ (modularOperator_isSelfAdjoint hP hΩ C hC)
    (modularOperator_spectralMeasure_Iic_zero hP hΩ C hC) _
    (modularOperator_properties hM hξ J hJ).1 W V hV hcomm
    (ModularKMSGraphTransfer.signed_maps_graph hP hΩ C hC hM hξ J hJ W V j k hk hjW hkV hRel)
end
end ExpectationGap.ModularSignedGraphFixed
#print axioms ExpectationGap.ModularSignedGraphFixed.fixed_of_relative_KMS
