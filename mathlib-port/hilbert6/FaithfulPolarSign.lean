import ModularSignedGraphFixed
import StateCentralizerDominance
import MathlibGNSTomitaClosure

/-! On a faithful support corner, the actual scalar polar sign of a normal
Hermitian bimodule functional commutes with the embedded algebra. The
functionals may be unnormalized. No relative KMS or sign-unitary hypothesis. -/
open Set ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexOrder
open Hilbert6.Modular
namespace ExpectationGap.FaithfulPolarSign
open StateCentralizerDominance ModularKMSCyclicCore ModularKMSGraphTransfer ModularSignedGraphFixed
open Candidate2DominatedGNS Candidate2MathlibGNS
noncomputable section

variable {A P : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [PartialOrder P] [StarOrderedRing P] [PartialOrder A] [StarOrderedRing A]

abbrev orbit (ω : A →ₚ[ℂ] ℂ) (x : A) : ω.GNS := (ω.toPreGNS x : ω.GNS)
def pairs (ω : A →ₚ[ℂ] ℂ) : Set (ω.GNS × ω.GNS) :=
  {u | ∃ b c : A, u = (orbit ω b, orbit ω c) ∧ ∀ z, ω (b*z) = ω (z*c)}
theorem graph_eq (ω : A →ₚ[ℂ] ℂ)
    (hM : IsVonNeumannSet (range ω.gnsStarAlgHom))
    (hΩ : IsCyclicSeparatingVector (range ω.gnsStarAlgHom) (cyclicVector ω))
    (C : ω.GNS ≃ₗᵢ⋆[ℂ] ω.GNS) (hC : Function.Involutive C) :
    ((modularOperator (range ω.gnsStarAlgHom) (cyclicVector ω) C).graph : Set _) = closure (pairs ω) := by
  rw [modular_graph_eq_closure_cyclicPairs hM hΩ C hC]
  congr 1
  ext u
  constructor
  · rintro ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,hu,hK⟩
    refine ⟨b,c,by simpa only [gns_apply_cyclicVector] using hu, fun z => ?_⟩
    simpa only [← map_mul, ← vector_value] using hK _ ⟨z,rfl⟩
  · rintro ⟨b,c,hu,hK⟩
    refine ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,by simpa only [gns_apply_cyclicVector] using hu,?_⟩
    rintro _ ⟨z,rfl⟩
    simpa only [← map_mul, ← vector_value] using hK z

/-- Algebraic sign commutation for faithful positive GNS data whose actual ranges
are standard. Both completed comparison maps and their graph laws are constructed. -/
theorem commutes_of_supported_polar (φ : P →P[ℂ] ℂ)
    (hφ : ∀ x, 0 ≤ x → φ x = 0 → x = 0) (ρ : A →ₚ[ℂ] ℂ)
    (hρ : ∀ a, ρ (star a * a) = 0 → a=0)
    (hP : IsVonNeumannSet (range φ.toPositiveLinearMap.gnsStarAlgHom))
    (hΩ : IsCyclicSeparatingVector (range φ.toPositiveLinearMap.gnsStarAlgHom)
      (cyclicVector φ.toPositiveLinearMap))
    (hM : IsVonNeumannSet (range ρ.gnsStarAlgHom))
    (hξ : IsCyclicSeparatingVector (range ρ.gnsStarAlgHom) (cyclicVector ρ))
    (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P) (s : A) (hs : s * s = 1)
    (hsStar : IsSelfAdjoint s) (hStar : ∀ x, S (star x) = star (S x))
    (hL : ∀ p x, S (j p * x) = p * S x)
    (hR : ∀ x p, S (x * j p) = S x * p)
    (hPolar : ∀ x, φ (S x) = ρ (s * x)) : ∀ p, Commute s (j p) := by
  let θ := φ.toPositiveLinearMap
  obtain ⟨W,hW,-⟩ := exists_bounded_GNS_map_of_supported_polar φ hφ ρ j S s hs hsStar hStar hR hPolar
  let u : unitary A := ⟨s, by constructor <;> simpa only [hsStar.star_eq] using hs⟩
  let α := (Unitary.conjStarAlgAut ℂ A u).toStarAlgHom
  have hα (x : A) : α x = s*x*s := by
    change s * x * star s = _; rw [hsStar.star_eq]
  have hinvα (x : A) : α (α x) = x := by simp only [hα, mul_assoc, hs, mul_one, ← mul_assoc s s, one_mul]
  have hcentral (x : A) : ρ (s*x) = ρ (x*s) := by
    have h := congrArg star (hPolar (star x))
    rw [hStar, map_star, star_star, ← map_star ρ, star_mul, star_star, hsStar.star_eq, hPolar] at h
    exact h
  have hstate (x : A) : ρ (α x) = ρ x := by
    rw [hα, mul_assoc, hcentral (x*s), mul_assoc, hs, mul_one]
  have hdom (x : A) (_ : 0 ≤ x) : ρ (α x) ≤ ((1:ℝ):ℂ) * ρ x := by simp [hstate]
  let V := comparison ρ ρ α (zero_le_one' ℝ) hdom
  have hV (x : A) : V (orbit ρ x) = orbit ρ (α x) := comparison_apply_cyclic ρ ρ α _ hdom x
  have hVI : Function.Involutive V := by
    intro x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (V.continuous.comp V.continuous) continuous_id
    | ih a =>
      obtain ⟨a,rfl⟩ := ρ.toPreGNS.surjective a
      change V (V (orbit ρ a)) = orbit ρ a
      rw [hV,hV,hinvα]
  obtain ⟨_,pBase,-⟩ := exists_hilbertBasis ℂ θ.GNS
  obtain ⟨_,aBase,-⟩ := exists_hilbertBasis ℂ ρ.GNS
  let C := referenceConjugation pBase
  let J := referenceConjugation aBase
  have hC := (referenceConjugation_properties pBase).1
  have hJ := (referenceConjugation_properties aBase).1
  let DS := modularOperator (range θ.gnsStarAlgHom) (cyclicVector θ) C
  let DT := modularOperator (range ρ.gnsStarAlgHom) (cyclicVector ρ) J
  have hGS : (DS.graph : Set _) = closure (pairs θ) := graph_eq θ hP hΩ C hC
  have hGT : (DT.graph : Set _) = closure (pairs ρ) := graph_eq ρ hM hξ J hJ
  have hClosed := (modularOperator_isSelfAdjoint hM hξ J hJ).isClosed
  have hVg : ∀ p ∈ DT.graph, (V p.1,V p.2) ∈ DT.graph := by
    let f : ρ.GNS × ρ.GNS → ρ.GNS × ρ.GNS := fun u => (V u.1,V u.2)
    have hf : Continuous f := (V.continuous.comp continuous_fst).prodMk (V.continuous.comp continuous_snd)
    have hsets : pairs ρ ⊆ f ⁻¹' (DT.graph : Set _) := by
      rintro _ ⟨b,c,rfl,hbc⟩
      change (V (orbit ρ b), V (orbit ρ c)) ∈ (DT.graph : Set _)
      rw [hGT, hV, hV]
      apply subset_closure
      refine ⟨α b, α c, rfl, fun z => ?_⟩
      calc
        ρ (α b*z) = ρ (b*α z) := by rw [← hstate (b*α z),map_mul α,hinvα]
        _ = ρ (α z*c) := hbc _
        _ = ρ (z*α c) := by rw [← hstate (α z*c),map_mul α,hinvα]
    exact fun u hu => closure_minimal hsets (hClosed.preimage hf) (hGT ▸ hu)
  have hVWg : ∀ p ∈ DS.graph, (V (W p.1), W p.2) ∈ DT.graph := by
    let f : θ.GNS × θ.GNS → ρ.GNS × ρ.GNS := fun u => (V (W u.1), W u.2)
    have hf : Continuous f := (V.continuous.comp (W.continuous.comp continuous_fst)).prodMk
      (W.continuous.comp continuous_snd)
    have hsets : pairs θ ⊆ f ⁻¹' (DT.graph : Set _) := by
      rintro _ ⟨b,c,rfl,hbc⟩
      change (V (W (orbit θ b)), W (orbit θ c)) ∈ (DT.graph : Set _)
      rw [hGT, hW b, hW c, hV]
      apply subset_closure
      refine ⟨α (j b),j c,rfl,fun z => ?_⟩
      calc
        ρ (α (j b)*z) = φ (S (j b * (s*z))) := by rw [hPolar, hα]; simp only [mul_assoc]
        _ = φ (b * S (s*z)) := by rw [hL]
        _ = φ (S (s*z) * c) := hbc _
        _ = ρ (s * ((s*z)*j c)) := by rw [← hR,hPolar]
        _ = ρ (z*j c) := by rw [← mul_assoc, ← mul_assoc, hs, one_mul]
    exact fun u hu => closure_minimal hsets (hClosed.preimage hf) (hGS ▸ hu)
  have hVW := fixed_of_signed_graph DS (modularOperator_isSelfAdjoint hP hΩ C hC)
    (modularOperator_spectralMeasure_Iic_zero hP hΩ C hC) DT
    (modularOperator_properties hM hξ J hJ).1 W V hVI hVg hVWg
  intro p
  have hh := DFunLike.congr_fun hVW (orbit θ p)
  change V (W (orbit θ p)) = W (orbit θ p) at hh
  rw [hW,hV] at hh
  have hdz : ρ.gnsStarAlgHom (α (j p) - j p) (cyclicVector ρ) = 0 := by
    rw [map_sub,sub_apply,gns_apply_cyclicVector,gns_apply_cyclicVector,sub_eq_zero]; exact hh
  have he := sub_eq_zero.mp (separating_orbit ρ hρ _ hdz)
  rw [hα] at he
  change s*j p = j p*s
  calc
    s*j p = (s*j p*s)*s := by rw [mul_assoc, hs, mul_one]
    _ = _ := by rw [he]

section Concrete
set_option maxHeartbeats 1000000
attribute [local instance] ExpectationGap.ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem standard_range (N : VonNeumannAlgebra H) (ω : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hn : Candidate2ConcreteNormalJordan.IsUltraweak N ω)
    (hf : ∀ a, ω (star a * a) = 0 → a=0) :
    IsVonNeumannSet (range ω.gnsStarAlgHom) ∧
      IsCyclicSeparatingVector (range ω.gnsStarAlgHom) (cyclicVector ω) := by
  obtain ⟨F,hF,hv⟩ := mathlib_standard_pair N ω hn hf
  rw [← hF]
  exact ⟨⟨fun _ hx => star_mem (s := F) hx, F.centralizer_centralizer⟩,hv⟩

/-- No ambient standard-pair hypothesis remains: faithful normal functionals
on concrete von Neumann algebras yield the exact standard pairs canonically. -/
theorem commutes_of_faithful_normal_polar (P : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (φ : P.toStarSubalgebra →P[ℂ] ℂ) (hnφ : Candidate2ConcreteNormalJordan.IsUltraweak P φ)
    (hfφ : ∀ x, 0 ≤ x → φ x = 0 → x = 0)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (hnρ : Candidate2ConcreteNormalJordan.IsUltraweak N ρ)
    (hfρ : ∀ a, ρ (star a * a) = 0 → a=0)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (S : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (s : N.toStarSubalgebra) (hs : s*s=1) (hsStar : IsSelfAdjoint s)
    (hStar : ∀ x, S (star x) = star (S x))
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ x p, S (x * j p) = S x * p)
    (hPolar : ∀ x, φ (S x) = ρ (s*x)) : ∀ p, Commute s (j p) := by
  obtain ⟨hP,hΩ⟩ := standard_range P φ.toPositiveLinearMap hnφ
    (fun a h => star_mul_self_eq_zero.mp (hfφ _ (star_mul_self_nonneg a) h))
  obtain ⟨hM,hξ⟩ := standard_range N ρ hnρ hfρ
  exact commutes_of_supported_polar φ hfφ ρ hfρ hP hΩ hM hξ j S s hs hsStar hStar hL hR hPolar
end Concrete
end
end ExpectationGap.FaithfulPolarSign
#print axioms ExpectationGap.FaithfulPolarSign.commutes_of_supported_polar

#print axioms ExpectationGap.FaithfulPolarSign.commutes_of_faithful_normal_polar
