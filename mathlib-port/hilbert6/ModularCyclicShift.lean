import Hilbert6.Operators.Modular.VanDaele

/-! Reading the scalar KMS shift directly off the modular graph. -/
open Hilbert6.Modular
open scoped InnerProductSpace ComplexConjugate
namespace ExpectationGap.ModularCyclicShift
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalar_shift_of_modular_graph {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (J x) = x) {b c : H →L[ℂ] H} (hb : b ∈ M)
    (hp : (b Ω, c Ω) ∈ (modularOperator M Ω J).graph) :
    ∀ z ∈ M, ⟪Ω, (b * z) Ω⟫_ℂ = ⟪Ω, (z * c) Ω⟫_ℂ := by
  obtain ⟨⟨y, hy⟩, hyb, hval⟩ := (LinearPMap.mem_graph_iff _).1 hp
  change y = b Ω at hyb
  subst y
  obtain ⟨hS, hTest⟩ := (mem_modularOperator_iff hM hΩ J hJ (b Ω) (c Ω)).1 ⟨hy, hval⟩
  obtain ⟨_, heb⟩ := tomitaOperator_apply_of_mem hM hΩ J hJ hb
  intro z hz
  obtain ⟨hzS, hez⟩ := tomitaOperator_apply_of_mem hM hΩ J hJ (hM.1 z hz)
  have h := hTest ⟨star z Ω, hzS⟩
  rw [heb, hez, star_star] at h
  change ⟪Ω, b (z Ω)⟫_ℂ = ⟪Ω, z (c Ω)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left b (z Ω) Ω, ← ContinuousLinearMap.adjoint_inner_left z (c Ω) Ω]
  change ⟪star b Ω, z Ω⟫_ℂ = ⟪star z Ω, c Ω⟫_ℂ
  rw [← inner_conj_symm, h, inner_conj_symm]
end
end ExpectationGap.ModularCyclicShift
