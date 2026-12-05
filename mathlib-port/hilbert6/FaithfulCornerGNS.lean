import CornerExpectationAdapter
import NormalGNSKaplansky
import CommutantCyclicity
import BoundedWOTOperatorNormality

/-!
# Faithful tracial GNS matching on the cyclic correspondence subspace

The actual cyclic left orbit of a central vector is already the GNS
space of its restricted coefficient. This construction does not use
a separately chosen scalar state or an abstract GNS representation.
Faithfulness gives injectivity and separation. Normality is obtained
from weak-operator continuity on the norm balls, using the checked
bounded-ball criterion. The replayed pinned Kaplansky theorem supplies
the precise bounded bicommutant density needed by the cyclic image.
-/

noncomputable section

open ContinuousLinearMap Set Topology MulOpposite
open scoped InnerProduct InnerProductSpace Topology

namespace Candidate2FaithfulCornerGNS

open Candidate2CornerFixed Candidate2CornerExpectation Candidate2NormalGNS
open Candidate2BoundedWOTScalar ExpectationGap.ConcreteVectorState

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

local notation "𝓑(" K ")" => (K →L[ℂ] K)

variable {H K J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

section Cyclic

variable {A : Type*} [CStarAlgebra A] (ρ : A →⋆ₐ[ℂ] 𝓑(J)) (ξ : J)

def cyclicOrbit : A →ₗ[ℂ] J :=
  (ContinuousLinearMap.apply ℂ J ξ).toLinearMap.comp ρ.toLinearMap

def cyclicSpace : Submodule ℂ J := (cyclicOrbit ρ ξ).range.topologicalClosure

instance : CompleteSpace (cyclicSpace ρ ξ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem invariant_cyclicSpace (a : A) {x : J} (hx : x ∈ cyclicSpace ρ ξ) :
    ρ a x ∈ cyclicSpace ρ ξ := by
  suffices cyclicSpace ρ ξ ≤ (cyclicSpace ρ ξ).comap (ρ a).toLinearMap from this hx
  apply Submodule.topologicalClosure_minimal
  · rintro _ ⟨b, rfl⟩
    apply (cyclicOrbit ρ ξ).range.le_topologicalClosure
    exact ⟨a * b, by simp [cyclicOrbit, map_mul, mul_apply_eq_comp]⟩
  · exact (Submodule.isClosed_topologicalClosure _).preimage (ρ a).continuous

/-- The represented action on the actual GNS space is the restriction
of the original left action to its cyclic closed subspace. -/
def cyclicRepresentation : A →⋆ₐ[ℂ] 𝓑(cyclicSpace ρ ξ) where
  toFun a := (ρ a).restrict fun _ h => invariant_cyclicSpace ρ ξ a h
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 (x : J) = x
    rw [map_one, one_apply_eq_self]
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 0 (x : J) = 0
    rw [map_zero, zero_apply]
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (a * b) (x : J) = ρ a (ρ b (x : J))
    rw [map_mul, mul_apply_eq_comp]
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (a + b) (x : J) = ρ a (x : J) + ρ b (x : J)
    rw [map_add, add_apply]
  commutes' t := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (algebraMap ℂ A t) (x : J) = t • (x : J)
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  map_star' a := by
    rw [star_eq_adjoint]
    apply (eq_adjoint_iff _ _).2
    intro x y
    change ⟪ρ (star a) (x : J), (y : J)⟫_ℂ = ⟪(x : J), ρ a (y : J)⟫_ℂ
    rw [map_star, star_eq_adjoint, adjoint_inner_left]

@[simp] theorem cyclicRepresentation_coe (a : A) (x : cyclicSpace ρ ξ) :
    ((cyclicRepresentation ρ ξ a x : cyclicSpace ρ ξ) : J) = ρ a (x : J) := rfl

/-- The original vector considered as a vector in its GNS space. -/
def cyclicVector : cyclicSpace ρ ξ :=
  ⟨ξ, (cyclicOrbit ρ ξ).range.le_topologicalClosure ⟨1, by simp [cyclicOrbit]⟩⟩

theorem cyclicVector_cyclic :
    DenseRange fun a => cyclicRepresentation ρ ξ a (cyclicVector ρ ξ) := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' Set.range (fun a => cyclicRepresentation ρ ξ a (cyclicVector ρ ξ)) =
      ((cyclicOrbit ρ ξ).range : Set J) := by
    ext y
    constructor
    · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨cyclicRepresentation ρ ξ a (cyclicVector ρ ξ), ⟨a, rfl⟩, rfl⟩
  rw [he]
  exact x.property

theorem coefficient_matches (a : A) :
    functional ρ ξ a = ⟪cyclicVector ρ ξ, cyclicRepresentation ρ ξ a (cyclicVector ρ ξ)⟫_ℂ :=
  rfl

theorem cyclicRepresentation_injective (hfaith : ∀ a, ρ a ξ = 0 → a = 0) :
    Function.Injective (cyclicRepresentation ρ ξ) := by
  intro a b hab
  have hz := congrArg (fun T : 𝓑(cyclicSpace ρ ξ) => (T (cyclicVector ρ ξ) : J)) hab
  change ρ a ξ = ρ b ξ at hz
  apply sub_eq_zero.mp
  apply hfaith
  rw [map_sub, sub_apply, hz, sub_self]

end Cyclic


/-- A star equivalence is an algebraic equivalence of the represented
operator-norm balls. No topology has been changed on these subtypes. -/
def equivUnitBall (S : VonNeumannAlgebra K) (T : VonNeumannAlgebra H)
    (i : S.toStarSubalgebra ≃⋆ₐ[ℂ] T.toStarSubalgebra) : UnitBall S ≃ UnitBall T where
  toFun a := ⟨normToWOT T (i (wotToNorm S a.val)), by
    change ‖i.toStarAlgHom (wotToNorm S a.val)‖ ≤ 1
    rw [NonUnitalStarAlgHom.norm_map i.toStarAlgHom i.injective]
    exact a.property⟩
  invFun a := ⟨normToWOT S (i.symm (wotToNorm T a.val)), by
    change ‖i.symm.toStarAlgHom (wotToNorm T a.val)‖ ≤ 1
    rw [NonUnitalStarAlgHom.norm_map i.symm.toStarAlgHom i.symm.injective]
    exact a.property⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change ContinuousLinearMapWOT.ofCLM (i.symm (i (wotToNorm S a.val))).val = a.val.val
    rw [i.symm_apply_apply]
    rfl
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change ContinuousLinearMapWOT.ofCLM (i (i.symm (wotToNorm T a.val))).val = a.val.val
    rw [i.apply_symm_apply]
    rfl

private theorem unitBall_compact (S : VonNeumannAlgebra K) : CompactSpace (UnitBall S) := by
  have hc : IsCompact {T : K →WOT[ℂ] K | T.toCLM ∈ S ∧ ‖T.toCLM‖ ≤ (1 : ℝ)} := by
    simpa only [ContinuousLinearMapWOT.toCLM_zero, sub_zero] using
      ExpectationGapWOT.isCompact_vonNeumann_ball S 0 1
  let f : UnitBall S → K →WOT[ℂ] K := fun a => a.val.val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  apply isCompact_univ_iff.mp
  apply hf.isCompact_iff.mpr
  convert hc using 1
  ext a
  constructor
  · rintro ⟨b, -, rfl⟩
    exact ⟨b.val.property, b.property⟩
  · rintro ⟨hS, hnorm⟩
    exact ⟨⟨⟨a, hS⟩, hnorm⟩, mem_univ _, rfl⟩

/-- A WOT-continuous star equivalence on the unit ball has a normal
inverse by compactness and the full bounded-WOT map criterion. -/
theorem normal_inverse_of_continuous_unitBall (S : VonNeumannAlgebra K) (T : VonNeumannAlgebra H)
    (i : S.toStarSubalgebra ≃⋆ₐ[ℂ] T.toStarSubalgebra)
    (hball : Continuous (equivUnitBall S T i)) :
    Continuous[ultraweakTopology T, ultraweakTopology S]
      (fun a : WOTCarrier T => normToWOT S (i.symm (wotToNorm T a))) := by
  let b := equivUnitBall S T i
  let : CompactSpace (UnitBall S) := unitBall_compact S
  have hs : Continuous b.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 hball
  let F := ExpectationGap.Statement.boundedInclusion i.symm.toStarAlgHom i.symm.injective
  have hf : Continuous (fun a : UnitBall T =>
      ContinuousLinearMapWOT.ofCLM (F (wotToNorm T a.val)).val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp hs
  exact Candidate2BoundedWOTOperator.continuous_ultraweak_of_wotUnitBall_map T S F hf

section Model

variable (P : VonNeumannAlgebra K) (ρ : P.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (ξ : J)

local notation "G" => cyclicSpace ρ ξ
local notation "π" => cyclicRepresentation ρ ξ
local notation "Ω" => cyclicVector ρ ξ

/-- The precise bounded density input for the concrete cyclic image. -/
def HasBoundedDensity : Prop :=
  ∀ T : (G) →WOT[ℂ] (G), T.toCLM ∈ Set.centralizer (Set.centralizer (Set.range π)) →
    T ∈ closure {a : (G) →WOT[ℂ] (G) | a.toCLM ∈ Set.range π ∧ ‖a.toCLM‖ ≤ ‖T.toCLM‖}

theorem rep_bicommutant_eq_range (hfaith : ∀ a, ρ a ξ = 0 → a = 0)
    (hnorm : NormalCoefficient P ρ ξ) (hden : HasBoundedDensity P ρ ξ) :
    Set.centralizer (Set.centralizer (Set.range π)) = Set.range π :=
  bicommutant_eq_range_of_bounded_density P π Ω (cyclicRepresentation_injective ρ ξ hfaith)
    (cyclicVector_cyclic ρ ξ) (functional ρ ξ) hnorm (coefficient_matches ρ ξ) hden

/-- The bundled concrete tracial GNS range. -/
def model (hfaith : ∀ a, ρ a ξ = 0 → a = 0)
    (hnorm : NormalCoefficient P ρ ξ) (hden : HasBoundedDensity P ρ ξ) :
    VonNeumannAlgebra (G) := by
  refine ⟨(cyclicRepresentation ρ ξ).range, ?_⟩
  change Set.centralizer (Set.centralizer (Set.range π)) = Set.range π
  exact rep_bicommutant_eq_range P ρ ξ hfaith hnorm hden

variable (hfaith : ∀ a, ρ a ξ = 0 → a = 0)
  (hnorm : NormalCoefficient P ρ ξ) (hden : HasBoundedDensity P ρ ξ)

local notation "M" => model P ρ ξ hfaith hnorm hden

/-- The original algebra is identified with its actual cyclic image. -/
def modelEquiv : P.toStarSubalgebra ≃⋆ₐ[ℂ] (M).toStarSubalgebra := by
  let f : P.toStarSubalgebra →⋆ₐ[ℂ] (M).toStarSubalgebra :=
    (cyclicRepresentation ρ ξ).codRestrict (M).toStarSubalgebra (fun a => ⟨a, rfl⟩)
  refine StarAlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    exact cyclicRepresentation_injective ρ ξ hfaith (congrArg (fun x : (M).toStarSubalgebra => x.val) hab)
  · intro a
    obtain ⟨b, hb⟩ := a.property
    exact ⟨b, Subtype.ext hb⟩

local notation "e" => modelEquiv P ρ ξ hfaith hnorm hden

@[simp] theorem modelEquiv_coe (a : P.toStarSubalgebra) : (e a).val = π a := rfl

theorem model_cyclic : DenseRange fun a : (M).toStarSubalgebra => a.val Ω := by
  refine (cyclicVector_cyclic ρ ξ).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨e a, rfl⟩

theorem model_separating : ∀ a ∈ (M), a Ω = 0 → a = 0 := by
  intro a ha ha0
  obtain ⟨b, rfl⟩ := ha
  have h := congrArg Subtype.val ha0
  change ρ b ξ = 0 at h
  rw [hfaith b h, map_zero]

theorem model_commutant_cyclic : DenseRange fun a : ((M).commutant).toStarSubalgebra => a.val Ω := by
  have h := Candidate2ModularBridge.dense_commutant_orbit_of_separating M Ω
    (model_separating P ρ ξ hfaith hnorm hden)
  rw [← VonNeumannAlgebra.coe_commutant] at h
  rw [DenseRange]
  convert h using 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

set_option maxHeartbeats 600000 in
theorem model_tracial (hτ : ∀ a b, functional ρ ξ (a * b) = functional ρ ξ (b * a)) :
    Candidate2TracialGNS.IsTracialVector M Ω := by
  intro a b
  let a' := (e).symm a
  let b' := (e).symm b
  have ha : e a' = a := (e).apply_symm_apply a
  have hb : e b' = b := (e).apply_symm_apply b
  have hx (u v : P.toStarSubalgebra) : ((e u) * (e v)).val = π (u * v) :=
    congrArg (fun x : (M).toStarSubalgebra => x.val) ((map_mul (e) u v).symm)
  have hl : (a * b).val = π (a' * b') :=
    (congrArg (fun x : (M).toStarSubalgebra => x.val) (congrArg₂ (· * ·) ha.symm hb.symm)).trans
      (hx a' b')
  have hr : (b * a).val = π (b' * a') :=
    (congrArg (fun x : (M).toStarSubalgebra => x.val) (congrArg₂ (· * ·) hb.symm ha.symm)).trans
      (hx b' a')
  change ⟪Ω, (a * b).val Ω⟫_ℂ = ⟪Ω, (b * a).val Ω⟫_ℂ
  rw [hl, hr, ← coefficient_matches, ← coefficient_matches]
  exact hτ a' b'

/-- The cyclic model identification has a genuinely ultraweakly
continuous inverse, not only a bounded-net inverse. -/
theorem model_normal_inverse :
    Continuous[ultraweakTopology M, ultraweakTopology P]
      (fun a : WOTCarrier M => normToWOT P ((e).symm (wotToNorm M a))) := by
  apply normal_inverse_of_continuous_unitBall
  exact Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_repr_ball P π Ω
      (cyclicRepresentation_injective ρ ξ hfaith) (cyclicVector_cyclic ρ ξ) (functional ρ ξ)
      hnorm (coefficient_matches ρ ξ) 1) _) _

end Model


section Expectation

variable (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)

private def oppositeUnital {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) : Aᵐᵒᵖ →⋆ₐ[ℂ] Bᵐᵒᵖ where
  toFun a := op (f (unop a))
  map_zero' := congrArg op (map_zero f)
  map_one' := congrArg op (map_one f)
  map_add' a b := congrArg op (map_add f (unop a) (unop b))
  map_mul' a b := congrArg op (map_mul f (unop b) (unop a))
  commutes' t := congrArg op (AlgHomClass.commutes f t)
  map_star' a := congrArg op (map_star f (unop a))

set_option maxHeartbeats 1000000 in
/-- A faithful normal central trace coefficient on the included range
gives a genuine normal conditional expectation onto the *original*
range, given bounded bicommutant density on its cyclic GNS space. -/
theorem exists_normal_expectation_of_faithful_central_of_bounded_density
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(J)) (ξ : J)
    (hNormal : NormalRepresentation N L) (hRestr : NormalCoefficient P (L.comp j) ξ)
    (hcomm : ∀ a b, Commute (L a) (R b)) (hcent : CentralVector j L R ξ)
    (hfaith : ∀ a, functional (L.comp j) ξ (star a * a) = 0 → a = 0)
    (hden : HasBoundedDensity P (L.comp j) ξ) :
    ∃ E : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j E ∧
        Continuous[ultraweakTopology N, ultraweakTopology P]
          (fun a : WOTCarrier N => normToWOT P (E (wotToNorm N a))) := by
  let ρ := L.comp j
  have hf (a : P.toStarSubalgebra) (ha : ρ a ξ = 0) : a = 0 :=
    hfaith a ((functional_eq_zero_iff_norm_sq P ρ ξ).2 ha)
  have hτ (a b : P.toStarSubalgebra) : functional ρ ξ (a * b) = functional ρ ξ (b * a) := by
    change functional L ξ (j (a * b)) = functional L ξ (j (b * a))
    simpa only [map_mul] using functional_centralizes j L R ξ hcomm hcent (j b) a
  let M := model P ρ ξ hf hRestr hden
  let e := modelEquiv P ρ ξ hf hRestr hden
  let Ω := cyclicVector ρ ξ
  let j' := j.comp e.symm.toStarAlgHom
  let R' := R.comp (oppositeUnital e.symm.toStarAlgHom)
  have hc' : ∀ a b, Commute (L a) (R' b) :=
    fun a b => hcomm a (op (e.symm (unop b)))
  have hcent' : CentralVector j' L R' ξ := fun b => hcent (e.symm b)
  have hstate (a : M.toStarSubalgebra) : functional L ξ (j' a) = ⟪Ω, a.val Ω⟫_ℂ := by
    let b := e.symm a
    have ha : (e b).val = a.val := congrArg (fun x : M.toStarSubalgebra => x.val) (e.apply_symm_apply a)
    have hπ : (e b).val = cyclicRepresentation ρ ξ b := rfl
    have h := coefficient_matches ρ ξ b
    change functional L ξ (j' a) = ⟪Ω, a.val Ω⟫_ℂ
    calc
      _ = functional ρ ξ b := rfl
      _ = ⟪Ω, cyclicRepresentation ρ ξ b Ω⟫_ℂ := h
      _ = _ := by rw [← hπ, ha]
  obtain ⟨E, hE, hEN⟩ := exists_normal_expectation_of_tracial_model N M j' Ω
    (model_cyclic P ρ ξ hf hRestr hden) (model_commutant_cyclic P ρ ξ hf hRestr hden)
    (model_tracial P ρ ξ hf hRestr hden hτ) L R' ξ hNormal hc' hcent' hstate
  exact transport_normal_expectation_of_normal_inverse N P M j e
    (model_normal_inverse P ρ ξ hf hRestr hden) E hE hEN

end Expectation


section PinnedDensity

variable (P : VonNeumannAlgebra K)

private theorem bounded_density_of_repr {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] 𝓑(J)) (T : J →WOT[ℂ] J)
    (hT : T.toCLM ∈ Set.centralizer (Set.centralizer (Set.range π))) :
    T ∈ closure {a : J →WOT[ℂ] J | a.toCLM ∈ Set.range π ∧ ‖a.toCLM‖ ≤ ‖T.toCLM‖} :=
  bounded_bicommutant_density π.range T hT

/-- The pinned Kaplansky theorem supplies precisely the bounded weak
density used on the cyclic GNS representation. -/
theorem bounded_density_of_kaplansky (ρ : P.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (ξ : J) :
    HasBoundedDensity P ρ ξ :=
  bounded_density_of_repr (cyclicRepresentation ρ ξ)

set_option maxHeartbeats 1200000 in
/-- A faithful normal central coefficient gives a normal conditional
expectation onto the original range. The standard model and its normal
inverse are constructed inside the proof. -/
theorem exists_normal_expectation_of_faithful_central (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(J)) (ξ : J)
    (hNormal : NormalRepresentation N L) (hRestr : NormalCoefficient P (L.comp j) ξ)
    (hcomm : ∀ a b, Commute (L a) (R b)) (hcent : CentralVector j L R ξ)
    (hfaith : ∀ a, functional (L.comp j) ξ (star a * a) = 0 → a = 0) :
    ∃ E : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j E ∧
        Continuous[ultraweakTopology N, ultraweakTopology P]
          (fun a : WOTCarrier N => normToWOT P (E (wotToNorm N a))) :=
  exists_normal_expectation_of_faithful_central_of_bounded_density N P j L R ξ hNormal hRestr
    hcomm hcent hfaith (bounded_density_of_kaplansky P (L.comp j) ξ)

set_option maxHeartbeats 1200000 in
/-- When the inclusion itself is normal, the normality of the scalar
restriction follows from the normality of the ambient representation. -/
theorem exists_normal_expectation_of_faithful_central_normal_inclusion
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (hj : Continuous[ultraweakTopology P, ultraweakTopology N]
      (fun a : WOTCarrier P => normToWOT N (j (wotToNorm P a))))
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(J)) (ξ : J)
    (hNormal : NormalRepresentation N L)
    (hcomm : ∀ a b, Commute (L a) (R b)) (hcent : CentralVector j L R ξ)
    (hfaith : ∀ a, functional (L.comp j) ξ (star a * a) = 0 → a = 0) :
    ∃ E : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j E ∧
        Continuous[ultraweakTopology N, ultraweakTopology P]
          (fun a : WOTCarrier N => normToWOT P (E (wotToNorm N a))) := by
  apply exists_normal_expectation_of_faithful_central N P j L R ξ hNormal _ hcomm hcent hfaith
  exact @Continuous.comp _ _ _ (ultraweakTopology P) (ultraweakTopology N) inferInstance _ _
    (normalCoefficient_of_normalRepresentation N L hNormal ξ) hj

end PinnedDensity

end Candidate2FaithfulCornerGNS
