import Hilbert6.Operators.Modular.TakesakiKMS
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# A vector bound for the finite-range branch

For a self-adjoint algebra element a and a commutant effect B, the square of the
real part of ⟪a Ω, B Ω⟫ is bounded by the product of the Tomita diagonal
coefficient and the B-mass. All operators and the domains of the modular
square root are concrete. The only Von Neumann inputs are the usual
cyclic and separating vector and an involutive reference conjugation.

Hilbert6 and Mathlib pins and the local axiom audit are recorded in
MODULAR-DEPENDENCY.md. The file does not construct the faithful normal
GNS representation or the corner-induced bimodule, or prove the norm gap.
-/

open scoped InnerProductSpace ComplexConjugate

namespace Candidate2ModularBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem unbounded_form_cs (D : H →ₗ.[ℂ] H)
    (hp : ∀ x : D.domain, 0 ≤ (⟪(x : H), D x⟫_ℂ).re)
    (hs : ∀ x y : D.domain, ⟪(x : H), D y⟫_ℂ = ⟪D x, (y : H)⟫_ℂ)
    (x y : D.domain) :
    (⟪(x : H), D y⟫_ℂ).re ^ 2 ≤ (⟪(x : H), D x⟫_ℂ).re * (⟪(y : H), D y⟫_ℂ).re := by
  have hsym : (⟪(x : H), D y⟫_ℂ).re = (⟪(y : H), D x⟫_ℂ).re := by
    rw [hs, ← inner_conj_symm, Complex.conj_re]
  have hq := discrim_le_zero (a := (⟪(x : H), D x⟫_ℂ).re)
    (b := 2 * (⟪(x : H), D y⟫_ℂ).re) (c := (⟪(y : H), D y⟫_ℂ).re) (fun t => by
      have h := hp ((t : ℂ) • x + y)
      simp only [Submodule.coe_add, Submodule.coe_smul, LinearPMap.map_add, LinearPMap.map_smul, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      nlinarith only [h, congrArg (t * ·) hsym])
  unfold discrim at hq
  nlinarith only [hq]

end Candidate2ModularBridge

#print axioms Candidate2ModularBridge.unbounded_form_cs

namespace Candidate2ModularBridge

open scoped InnerProductSpace ComplexConjugate
open Hilbert6.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ x, J (J x) = x)
variable {B d : H →L[ℂ] H}

omit [CompleteSpace H] in
include hJ in
theorem nonneg_conjugated (hb : 0 ≤ B) (hx : ∀ x, d x = J (B (J x))) : 0 ≤ d := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hc := inner_map_map_of_conjLinearIsometry J.toLinearIsometry (B (J x)) (J x)
  change ⟪J (B (J x)), J (J x)⟫_ℂ = _ at hc
  rw [hJ, ← hx] at hc
  rw [hc, RCLike.conj_re]
  obtain ⟨hreal, hnonneg⟩ := (B.isPositive_iff_complex.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hb)) (J x)
  exact ⟨by rw [← hreal]; simp, hnonneg⟩

omit [CompleteSpace H] in
include hJ in
theorem effect_conjugated (hb : 0 ≤ B) (hB : B ≤ 1)
    (hx : ∀ x, d x = J (B (J x))) : 0 ≤ d ∧ d ≤ 1 := by
  refine ⟨nonneg_conjugated J hJ hb hx, sub_nonneg.mp ?_⟩
  apply nonneg_conjugated J hJ (B := 1-B) (sub_nonneg.mpr hB)
  intro x
  simp [LinearIsometryEquiv.map_sub, hx, hJ]

theorem diagonal_le_mass (Ω : H) (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (hb : 0 ≤ B)
    (comm : Commute d B) :
    (⟪d Ω, B Ω⟫_ℂ).re ≤ (⟪Ω, B Ω⟫_ℂ).re := by
  have h := Commute.mul_nonneg (sub_nonneg.mpr h₁) hb ((Commute.one_left B).sub_left comm)
  rw [sub_mul, one_mul] at h
  have hh := (ContinuousLinearMap.nonneg_iff_isPositive.mp h).re_inner_nonneg_right Ω
  change 0 ≤ (⟪Ω, B Ω - d (B Ω)⟫_ℂ).re at hh
  have hstar : d.adjoint = d := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact h₀.isSelfAdjoint.star_eq
  rw [inner_sub_right, Complex.sub_re, ← hstar, ContinuousLinearMap.adjoint_inner_right] at hh
  linarith

end Candidate2ModularBridge

#print axioms Candidate2ModularBridge.effect_conjugated
#print axioms Candidate2ModularBridge.diagonal_le_mass

namespace Candidate2ModularBridge

open Hilbert6 Hilbert6.Modular Hilbert6.Spectral.Unbounded
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Set (H →L[ℂ] H)} {Ω : H}
variable (hM : IsVonNeumannSet M) (hv : IsCyclicSeparatingVector M Ω)
variable (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)

theorem modularConjugation_fixes :
    modularConjugation hM hv C hC Ω = Ω := by
  let sa := modularOperator_isSelfAdjoint hM hv C hC
  obtain ⟨hd, he⟩ := modularOperator_apply_self hM hv C hC
  have he1 : modularOperator M Ω C ⟨Ω,hd⟩ = ((1 : ℝ) : ℂ) • Ω := by simpa using he
  have hcut := spectralMeasure_singleton_apply_of_eigenvector sa hd he1
  have hcut' : spectralMeasure sa (Set.Icc (1 / ((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ)) Ω = Ω := by
    simpa using hcut
  obtain ⟨hs, _, heig, _⟩ := modularOperatorSqrt_eq_indicatorCpow hM hv C hC (n := 1) le_rfl hcut'
  obtain ⟨hf, _, hbound⟩ := indicatorCpow_bounds (n := 1) le_rfl (1 / 2)
  have hfix : modularOperatorSqrt hM hv C hC ⟨Ω, hs⟩ = Ω := by
    rw [heig, spectralMeasure_integral_apply_of_eigenvector sa hd he1 ⟨hf, _, fun x => (hbound x).1⟩]
    simp
  have h1 : (1 : H →L[ℂ] H) ∈ M := hM.2 ▸ Set.one_mem_centralizer
  obtain ⟨_, hJ⟩ := modularOperatorSqrt_apply_of_mem hM hv C hC h1
  simp only [one_apply_eq_self, star_one] at hJ
  exact hJ.symm.trans hfix

theorem diagonal_nonneg (a : H →L[ℂ] H) (ha : a ∈ M) (hsa : IsSelfAdjoint a) :
    0 ≤ (⟪a Ω, modularConjugationConj hM hv C hC a Ω⟫_ℂ).re := by
  obtain ⟨hd, he⟩ := modularOperatorSqrt_apply_of_mem hM hv C hC ha
  have hp : IsPositive (modularOperatorSqrt hM hv C hC) :=
    (absoluteValue_closed (linearizedTomita_closure_polar_hyps hM hv C hC).1
       (linearizedTomita_closure_polar_hyps hM hv C hC).2.1).1
  rw [hsa.star_eq] at he
  rw [(modularConjugationConj_apply hM hv C hC a).1, modularConjugation_fixes hM hv C hC, ← he]
  exact hp.2 ⟨_,hd⟩

/-- The finite-branch real Cauchy-Schwarz estimate for the actual Tomita pairing. -/
theorem real_pairing_cs (a d : H →L[ℂ] H) (ha : a ∈ M) (hd : d ∈ M)
    (hsa : IsSelfAdjoint a) (hsd : IsSelfAdjoint d) :
    (⟪a Ω, modularConjugationConj hM hv C hC d Ω⟫_ℂ).re ^ 2 ≤
      (⟪a Ω, modularConjugationConj hM hv C hC a Ω⟫_ℂ).re *
      (⟪d Ω, modularConjugationConj hM hv C hC d Ω⟫_ℂ).re := by
  obtain ⟨h₁, e₁⟩ := modularOperatorSqrt_apply_of_mem hM hv C hC ha
  obtain ⟨h₂, e₂⟩ := modularOperatorSqrt_apply_of_mem hM hv C hC hd
  have hp : IsPositive (modularOperatorSqrt hM hv C hC) :=
    (absoluteValue_closed (linearizedTomita_closure_polar_hyps hM hv C hC).1
      (linearizedTomita_closure_polar_hyps hM hv C hC).2.1).1
  rw [hsa.star_eq] at e₁
  rw [hsd.star_eq] at e₂
  simp only [(modularConjugationConj_apply hM hv C hC _).1, modularConjugation_fixes hM hv C hC]
  simp only [← e₁, ← e₂]
  exact unbounded_form_cs _ hp.2 hp.1 ⟨_,h₁⟩ ⟨_,h₂⟩

/-- Single normal finite-branch estimate in the concrete standard pair. -/
theorem commutant_effect_pairing_bound (a B : H →L[ℂ] H) (ha : a ∈ M)
    (hsa : IsSelfAdjoint a) (hB : B ∈ Set.centralizer M) (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    (⟪a Ω, B Ω⟫_ℂ).re ^ 2 ≤
      (⟪a Ω, modularConjugationConj hM hv C hC a Ω⟫_ℂ).re * (⟪Ω, B Ω⟫_ℂ).re := by
  let J := modularConjugation hM hv C hC
  have hinv := (modularConjugation_involution hM hv C hC).1
  have hbim : B ∈ (fun x => modularConjugationConj hM hv C hC x) '' M := by
    rw [(tomita_theorem hM hv C hC).1]
    exact hB
  obtain ⟨d, hd, he⟩ := hbim
  change modularConjugationConj hM hv C hC d = B at he
  have hdb : ∀ x, d x = J (B (J x)) := by
    intro x
    rw [← he, (modularConjugationConj_apply hM hv C hC d).1]
    simp [J, hinv]
  obtain ⟨hd0,hd1⟩ := effect_conjugated J hinv h0 h1 hdb
  have h := real_pairing_cs hM hv C hC a d ha hd hsa hd0.isSelfAdjoint
  rw [he] at h
  exact h.trans <| mul_le_mul_of_nonneg_left
    (diagonal_le_mass Ω hd0 hd1 h0 (Set.mem_centralizer_iff.mp hB d hd))
    (diagonal_nonneg hM hv C hC a ha hsa)

end Candidate2ModularBridge

#print axioms Candidate2ModularBridge.modularConjugation_fixes
#print axioms Candidate2ModularBridge.diagonal_nonneg

#print axioms Candidate2ModularBridge.real_pairing_cs

#print axioms Candidate2ModularBridge.commutant_effect_pairing_bound
