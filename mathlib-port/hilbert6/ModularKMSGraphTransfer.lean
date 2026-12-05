import ModularKMSCyclicCore
import Hilbert6.Operators.Modular.Intertwining

/-! Domain-exact transfer from the ordinary cyclic KMS identity between two standard pairs. -/
open Set
open scoped Topology ComplexConjugate InnerProductSpace
open Hilbert6.Modular Hilbert6.Spectral.Unbounded

namespace ExpectationGap.ModularKMSGraphTransfer
open ModularKMSCyclicCore
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Inverse of the scalar shift criterion on represented algebra vectors; the test
is only over bounded algebra operators, not over the unbounded Tomita domain. -/
theorem modular_graph_of_shift {M : Set (E →L[ℂ] E)} {Ω : E}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (J : E ≃ₗᵢ⋆[ℂ] E)
    (hJ : ∀ x, J (J x) = x) {b c : E →L[ℂ] E} (hb : b ∈ M)
    (hKMS : ∀ z ∈ M, ⟪Ω, (b * z) Ω⟫_ℂ = ⟪Ω, (z * c) Ω⟫_ℂ) :
    (b Ω, c Ω) ∈ (modularOperator M Ω J).graph := by
  have hAl (z : E →L[ℂ] E) (hz : z ∈ M) :
      ⟪star b Ω, star z Ω⟫_ℂ = ⟪z Ω, c Ω⟫_ℂ := by
    calc
      _ = ⟪Ω, b (star z Ω)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint b, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪Ω, star z (c Ω)⟫_ℂ := hKMS (star z) (hM.1 _ hz)
      _ = _ := by
        rw [ContinuousLinearMap.star_eq_adjoint z, ContinuousLinearMap.adjoint_inner_right]
  have hAdj := (mem_tomitaAdjoint_iff_inner_algebra hM hΩ J hJ _ _).2 hAl
  have hAll := (mem_tomitaAdjoint_iff hM hΩ J hJ _ _).1 hAdj
  obtain ⟨hbS,hSb⟩ := tomitaOperator_apply_of_mem hM hΩ J hJ hb
  obtain ⟨hd,hval⟩ := (mem_modularOperator_iff hM hΩ J hJ (b Ω) (c Ω)).2
    ⟨hbS, fun z => by rw [hSb, ← inner_conj_symm, hAll z, inner_conj_symm]⟩
  exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_,hd⟩, rfl, hval⟩

/-- The modular graph equals the closure of the cyclic pairs that satisfy scalar KMS. -/
theorem modular_graph_eq_closure_cyclicPairs {M : Set (E →L[ℂ] E)} {Ω : E}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (J : E ≃ₗᵢ⋆[ℂ] E)
    (hJ : ∀ x, J (J x) = x) :
    ((modularOperator M Ω J).graph : Set (E × E)) = closure (cyclicPairs M Ω) := by
  refine le_antisymm (modular_graph_le_closure_cyclicPairs hM hΩ J hJ) (closure_minimal ?_
    (modularOperator_isSelfAdjoint hM hΩ J hJ).isClosed)
  rintro _ ⟨b,hb,c,_,rfl,hK⟩
  exact modular_graph_of_shift hM hΩ J hJ hb hK

/-- Actual graphs, with no assumed source graph core and no target-domain condition.
The scalar interface is relative KMS on the two concrete represented orbits. -/
theorem signed_maps_graph {P : Set (E →L[ℂ] E)} {Ω : E}
    (hP : IsVonNeumannSet P) (hΩ : IsCyclicSeparatingVector P Ω)
    (C : E ≃ₗᵢ⋆[ℂ] E) (hC : ∀ x, C (C x) = x)
    {M : Set (F →L[ℂ] F)} {ξ : F}
    (hM : IsVonNeumannSet M) (hξ : IsCyclicSeparatingVector M ξ)
    (J : F ≃ₗᵢ⋆[ℂ] F) (hJ : ∀ x, J (J x) = x) (W : E →L[ℂ] F) (V : F →L[ℂ] F)
    (j k : (E →L[ℂ] E) → (F →L[ℂ] F))
    (hk : ∀ p ∈ P, k p ∈ M)
    (hjW : ∀ p ∈ P, W (p Ω) = j p ξ)
    (hkV : ∀ p ∈ P, V (j p ξ) = k p ξ)
    (hRel : ∀ b ∈ P, ∀ c ∈ P, (∀ z ∈ P, ⟪Ω, (b*z) Ω⟫_ℂ = ⟪Ω, (z*c) Ω⟫_ℂ) →
      ∀ z ∈ M, ⟪ξ, (k b*z) ξ⟫_ℂ = ⟪ξ, (z*j c) ξ⟫_ℂ) :
    ∀ p ∈ (modularOperator P Ω C).graph, (V (W p.1), W p.2) ∈ (modularOperator M ξ J).graph := by
  let f : E × E → F × F := fun p => (V (W p.1), W p.2)
  have hf : Continuous f := (V.continuous.comp (W.continuous.comp continuous_fst)).prodMk
    (W.continuous.comp continuous_snd)
  have hh : cyclicPairs P Ω ⊆ f ⁻¹' ((modularOperator M ξ J).graph : Set (F × F)) := by
    rintro _ ⟨b,hb,c,hc,rfl,hK⟩
    change (V (W (b Ω)), W (c Ω)) ∈ (modularOperator M ξ J).graph
    rw [hjW b hb, hkV b hb, hjW c hc]
    exact modular_graph_of_shift hM hξ J hJ (hk b hb) (hRel b hb c hc hK)
  exact fun p hp => closure_minimal hh ((modularOperator_isSelfAdjoint hM hξ J hJ).isClosed.preimage hf)
    (modular_graph_le_closure_cyclicPairs hP hΩ C hC hp)

end
end ExpectationGap.ModularKMSGraphTransfer

#print axioms ExpectationGap.ModularKMSGraphTransfer.modular_graph_eq_closure_cyclicPairs
#print axioms ExpectationGap.ModularKMSGraphTransfer.signed_maps_graph
