import OrdinaryScalarExtension
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Positive state lifting and GNS vector realization for ordinary transfer

The state-lifting theorem extends normalized positive functionals along an
injective unital star homomorphism by complex Hahn–Banach. The vector
realization theorem identifies the cyclic unit vector in Mathlib's GNS
space and supplies the input to ordinary scalar extension whenever an
intertwining GNS summand is available.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder

namespace ExpectationGap.OrdinaryStateLift

open ConcreteVectorState OrdinaryScalarExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Positive Hahn–Banach extension of a normalized state along an injective
unital star homomorphism. No representation or normality assumption enters. -/
theorem exists_normalized_state_extension {P : Type*} [CStarAlgebra P]
    [PartialOrder P] [StarOrderedRing P] (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (p : P →P[ℂ] ℂ) (hp : p 1 = 1) :
    ∃ q : A →P[ℂ] ℂ, q 1 = 1 ∧ ∀ x : P, q (j x) = p x := by
  let pL : P →L[ℂ] ℂ := p
  have hpN : ‖pL‖ = 1 := by
    have hr := congrArg Complex.re (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one p)
    simpa only [Complex.ofReal_re, hp, Complex.one_re] using hr
  let e : P ≃ₗᵢ[ℂ] j.toLinearMap.range :=
    ⟨LinearEquiv.ofInjective j.toLinearMap hj, fun x => NonUnitalStarAlgHom.norm_map j hj x⟩
  let g : j.toLinearMap.range →L[ℂ] ℂ :=
    pL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgN : ‖g‖ ≤ 1 := g.opNorm_le_bound zero_le_one fun x => by
    change ‖pL (e.symm x)‖ ≤ 1 * ‖x‖
    simpa only [hpN, e.symm.norm_map] using pL.le_opNorm (e.symm x)
  obtain ⟨qL, hq⟩ := exists_extension_norm_eq j.toLinearMap.range g
  have hqj (x : P) : qL (j x) = p x := by
    change qL (e x).val = p x
    rw [hq.1 (e x)]
    change pL (e.symm (e x)) = pL x
    rw [e.symm_apply_apply]
  have hq1 : qL 1 = 1 := by simpa only [map_one, hp] using hqj (1 : P)
  have : Nontrivial A := ⟨⟨0, 1, fun h => by
    have hc := congrArg qL h
    rw [map_zero, hq1] at hc
    exact zero_ne_one hc⟩⟩
  have hqN : ‖qL‖ = 1 := by
    refine le_antisymm (hq.2.trans_le hgN) ?_
    have hb := qL.le_opNorm (1 : A)
    rwa [hq1, norm_one, norm_one, mul_one] at hb
  let q : A →P[ℂ] ℂ :=
    { __ := qL, monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
        (by rw [hqN, hq1, Complex.ofReal_one]) }
  exact ⟨q, hq1, hqj⟩

/-- The representation of a subalgebra has the same state-vector property,
provided its underlying operators are the restrictions of those for the
larger represented algebra. The two target von Neumann algebras may differ. -/
theorem realizesStates_of_subrepresentation {P : Type*} [CStarAlgebra P]
    [PartialOrder P] [StarOrderedRing P] (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (M R : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra)
    (σ : P →⋆ₐ[ℂ] R.toStarSubalgebra) (hπ : RealizesStates M π)
    (hσ : ∀ x : P, (σ x).val = (π (j x)).val) : RealizesStates R σ := by
  intro p hp
  obtain ⟨q, hq, hqj⟩ := exists_normalized_state_extension j hj p hp
  obtain ⟨ξ, hξ, hξq⟩ := hπ q hq
  refine ⟨ξ, hξ, fun x => ?_⟩
  rw [vectorFunctional_apply, hσ, ← vectorFunctional_apply M, hξq, hqj]

/-- The distinguished vector in Mathlib's GNS space is already a unit vector
realizing the normalized state; no cyclicity hypothesis is needed here. -/
theorem exists_GNS_state_vector (p : A →P[ℂ] ℂ) (hp : p 1 = 1) :
    ∃ ξ : p.toPositiveLinearMap.GNS, ‖ξ‖ = 1 ∧ ∀ x : A,
      ⟪ξ, p.toPositiveLinearMap.gnsStarAlgHom x ξ⟫_ℂ = p x := by
  let f := p.toPositiveLinearMap
  let ξ₀ := f.toPreGNS (1 : A)
  let ξ : f.GNS := ξ₀
  refine ⟨ξ, ?_, ?_⟩
  · change ‖(ξ₀ : f.GNS)‖ = 1
    rw [UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def]
    simp only [ξ₀, PositiveLinearMap.ofPreGNS_toPreGNS, star_one, mul_one,
      show f 1 = 1 from hp, Complex.one_re, Real.sqrt_one]
  · intro x
    change ⟪(ξ₀ : f.GNS), f.gnsNonUnitalStarAlgHom x (ξ₀ : f.GNS)⟫_ℂ = p x
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
    change f (star (f.ofPreGNS ξ₀) * (x * f.ofPreGNS ξ₀)) = p x
    simp only [ξ₀, PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul, mul_one]
    rfl

/-- An isometric GNS copy for each normalized state supplies the exact
state-vector premise of ordinary extension. This is the interface to a
universal Hilbert direct sum, rather than an assumed scalar extension theorem. -/
theorem realizesStates_of_GNS_embeddings (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra)
    (hG : ∀ p : A →P[ℂ] ℂ, p 1 = 1 →
      ∃ j : p.toPositiveLinearMap.GNS →ₗᵢ[ℂ] H, ∀ (x : A) (v : p.toPositiveLinearMap.GNS),
        (π x).val (j v) = j (p.toPositiveLinearMap.gnsStarAlgHom x v)) :
    RealizesStates M π := by
  intro p hp
  obtain ⟨j, hj⟩ := hG p hp
  obtain ⟨ξ, hξ, hξp⟩ := exists_GNS_state_vector p hp
  refine ⟨j ξ, (j.norm_map ξ).trans hξ, fun x => ?_⟩
  rw [vectorFunctional_apply, hj, j.inner_map_map, hξp]

end ExpectationGap.OrdinaryStateLift
