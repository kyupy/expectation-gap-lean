import NormalPositiveSupport
import ConcreteNormalJordan
import NormalGNSKaplansky
import CommutantCyclicity
import ConcreteTomitaEffect
import SpatialOppositeAction

/-! Tomita's one-effect estimate on the given Mathlib GNS Hilbert space,
with the unnormalized canonical cyclic vector. -/
noncomputable section
open ContinuousLinearMap MulOpposite Set Topology
open scoped InnerProductSpace ComplexOrder
namespace Candidate2MathlibGNS
open Candidate2DominatedGNS Candidate2FinitePullback Candidate2ModularBridge
open Candidate2NormalGNS Candidate2SpatialRight ExpectationGap.ConcreteVectorState
open Hilbert6.Modular

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem vector_value (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ω a = ⟪cyclicVector ω, ω.gnsStarAlgHom a (cyclicVector ω)⟫_ℂ := by
  rw [gns_apply_cyclicVector]
  change ω a = ⟪(ω.toPreGNS 1 : ω.GNS), (ω.toPreGNS a : ω.GNS)⟫_ℂ
  rw [UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
  simp

theorem separating_orbit (ω : A →ₚ[ℂ] ℂ)
    (hf : ∀ a, ω (star a * a) = 0 → a = 0)
    (a : A) (ha : ω.gnsStarAlgHom a (cyclicVector ω) = 0) : a = 0 := by
  apply hf a
  rw [vector_value, map_mul, map_star, mul_apply_eq_comp, ha, map_zero, inner_zero_right]

theorem faithful_rep (ω : A →ₚ[ℂ] ℂ)
    (hf : ∀ a, ω (star a * a) = 0 → a = 0) : Function.Injective ω.gnsStarAlgHom := by
  intro a b h
  apply sub_eq_zero.mp
  apply separating_orbit ω hf
  rw [map_sub, h, sub_self, zero_apply]

/-- The faithful normal functional is already cyclic and separating on its exact positive-map GNS, without changing its mass. -/
theorem mathlib_standard_pair (M : VonNeumannAlgebra H) (ω : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hn : Candidate2ConcreteNormalJordan.IsUltraweak M ω)
    (hf : ∀ a, ω (star a * a) = 0 → a = 0) :
    ∃ F : VonNeumannAlgebra ω.GNS, (F : Set _) = Set.range ω.gnsStarAlgHom ∧
      IsCyclicSeparatingVector (F : Set _) (cyclicVector ω) := by
  let π := ω.gnsStarAlgHom
  let Ω := cyclicVector ω
  let φ := (Candidate2ScalarJordan.toPositiveContinuous ω).toContinuousLinearMap
  have hπ := faithful_rep ω hf
  have hcyc := dense_cyclicVector_orbit ω
  let F : VonNeumannAlgebra ω.GNS :=
    ⟨π.range, bicommutant_eq_range M π Ω hπ hcyc φ hn (vector_value ω)⟩
  have hsep : IsSeparatingVector (F : Set (ω.GNS →L[ℂ] ω.GNS)) Ω := by
    rintro x ⟨a, rfl⟩ hz
    rw [separating_orbit ω hf a hz, map_zero]
  have hdense : Dense ((fun a : ω.GNS →L[ℂ] ω.GNS => a Ω) '' (F : Set _)) := by
    change Dense ((fun a : ω.GNS →L[ℂ] ω.GNS => a Ω) '' Set.range π)
    rw [← Set.range_comp]
    exact hcyc
  have hF : IsVonNeumannSet (F : Set (ω.GNS →L[ℂ] ω.GNS)) :=
    ⟨fun _ ha => star_mem (s := F) ha, F.centralizer_centralizer⟩
  have hv : IsCyclicSeparatingVector (F : Set (ω.GNS →L[ℂ] ω.GNS)) Ω :=
    ⟨hdense, dense_commutant_orbit_of_separating F Ω hsep⟩
  exact ⟨F, rfl, hv⟩

/-- A genuine unital opposite action built from an involutive antiunitary. -/
def rightAction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Aᵐᵒᵖ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := oppositeAction J hJ π.toNonUnitalStarAlgHom
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_star' := map_star _
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change J ((star (π 1)) (J x)) = x
    rw [map_one, star_one, one_apply_eq_self, hJ]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    change c • antiunitaryConj J (star (π 1)) = _
    rw [map_one, star_one]
    have h : antiunitaryConj J (1 : H →L[ℂ] H) = 1 :=
      ContinuousLinearMap.ext fun x => hJ x
    rw [h, Algebra.algebraMap_eq_smul_one]

set_option maxHeartbeats 2400000 in
/-- The modular involution and bound act on the specified canonical
space; the representation and vector in the conclusion are not existential. -/
theorem concreteTomita (M : VonNeumannAlgebra H) (ω : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hn : Candidate2ConcreteNormalJordan.IsUltraweak M ω)
    (hf : ∀ a, ω (star a * a) = 0 → a = 0) :
    ∃ (J : ω.GNS ≃ₗᵢ⋆[ℂ] ω.GNS) (hJ : Function.Involutive J),
      (∀ a b, Commute (ω.gnsStarAlgHom a) (antiunitaryConj J (star (ω.gnsStarAlgHom b)))) ∧
      HasModularEffectBound ω (rightAction J hJ ω.gnsStarAlgHom) := by
  let π := ω.gnsStarAlgHom
  let Ω := cyclicVector ω
  let φ := (Candidate2ScalarJordan.toPositiveContinuous ω).toContinuousLinearMap
  have hπ := faithful_rep ω hf
  have hcyc := dense_cyclicVector_orbit ω
  let F : VonNeumannAlgebra ω.GNS :=
    ⟨π.range, bicommutant_eq_range M π Ω hπ hcyc φ hn (vector_value ω)⟩
  have hsep : IsSeparatingVector (F : Set (ω.GNS →L[ℂ] ω.GNS)) Ω := by
    rintro x ⟨a, rfl⟩ hz
    rw [separating_orbit ω hf a hz, map_zero]
  have hdense : Dense ((fun a : ω.GNS →L[ℂ] ω.GNS => a Ω) '' (F : Set _)) := by
    change Dense ((fun a : ω.GNS →L[ℂ] ω.GNS => a Ω) '' Set.range π)
    rw [← Set.range_comp]
    exact hcyc
  have hF : IsVonNeumannSet (F : Set (ω.GNS →L[ℂ] ω.GNS)) :=
    ⟨fun _ ha => star_mem (s := F) ha, F.centralizer_centralizer⟩
  have hv : IsCyclicSeparatingVector (F : Set (ω.GNS →L[ℂ] ω.GNS)) Ω :=
    ⟨hdense, dense_commutant_orbit_of_separating F Ω hsep⟩
  obtain ⟨ι, basis, -⟩ := exists_hilbertBasis ℂ ω.GNS
  let C := referenceConjugation basis
  have hC := (referenceConjugation_properties basis).1
  let J := modularConjugation hF hv C hC
  have hJ := (modularConjugation_involution hF hv C hC).1
  have heq (T : ω.GNS →L[ℂ] ω.GNS) :
      antiunitaryConj J T = modularConjugationConj hF hv C hC T := by
    ext x
    exact ((modularConjugationConj_apply hF hv C hC T).1 x).symm
  refine ⟨J, hJ, ?_, ?_⟩
  · intro a b
    have hcomm : modularConjugationConj hF hv C hC (star (π b)) ∈ Set.centralizer (F : Set _) := by
      rw [← (tomita_theorem hF hv C hC).1]
      exact ⟨star (π b), star_mem (s := F) (show π b ∈ F from ⟨b,rfl⟩), rfl⟩
    rw [heq]
    exact (Set.mem_centralizer_iff.mp hcomm) _ ⟨a,rfl⟩
  · intro a B ha hB0 hB1 hBcomm
    have hB : B ∈ Set.centralizer (F : Set _) := by
      apply Set.mem_centralizer_iff.mpr
      rintro _ ⟨x,rfl⟩
      exact (hBcomm x).symm.eq
    have hb := commutant_effect_pairing_bound hF hv C hC (π a) B ⟨a,rfl⟩
      (ha.map π) hB hB0 hB1
    change _ ≤ (⟪π a Ω, antiunitaryConj J (star (π a)) Ω⟫_ℂ).re * _
    have he : modularConjugationConj hF hv C hC (π a) = antiunitaryConj J (star (π a)) :=
      (heq (π a)).symm.trans (congrArg (antiunitaryConj J) (ha.map π).star_eq.symm)
    exact hb.trans_eq (congrArg (fun T : ω.GNS →L[ℂ] ω.GNS =>
      (⟪π a Ω, T Ω⟫_ℂ).re * (⟪Ω, B Ω⟫_ℂ).re) he)

end Candidate2MathlibGNS

#print axioms Candidate2MathlibGNS.mathlib_standard_pair
#print axioms Candidate2MathlibGNS.concreteTomita

