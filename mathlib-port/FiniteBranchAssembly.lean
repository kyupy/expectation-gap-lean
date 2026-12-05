import FiniteTesterEnsemble
import FinitePullbackPinch
import CornerFixedVectorExtension
import EffectFloorOnInclusion

/-!
# Finite branch assembly

The fixed normal scalar score and its pinch endpoint are connected
through an explicit support-corner correspondence model. The only
analytical premise in this handoff is provision of that model
(the modular estimate and induced diagonal identity, with normal left
action). The central vector and the subsequent faithful trace are conclusions.
-/

noncomputable section
open MulOpposite
open scoped BigOperators ComplexOrder InnerProductSpace Topology

namespace Candidate2FiniteBranch

open Candidate2AlgebraCorner Candidate2FinitePullback Candidate2FiniteTester
open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations
open Candidate2SignedRefinement Candidate2Refinement

local notation "𝓑(" K ")" => (K →L[ℂ] K)

universe uH uJ uK

variable {H : Type uH} {J : Type uJ} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- A map between concrete algebras is normal in the concrete ultraweak topologies. -/
def NormalMap (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (f : N.toStarSubalgebra → P.toStarSubalgebra) : Prop :=
  Continuous[ultraweakTopology N, ultraweakTopology P]
    (fun X : WOTCarrier N ↦ normToWOT P (f (wotToNorm N X)))

/-- Composition preserves normality for norm-level maps presented on the
concrete ultraweak copies. -/
theorem NormalMap.comp {I : Type*} [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra J} {S : VonNeumannAlgebra I}
    {f : N.toStarSubalgebra → P.toStarSubalgebra} {g : P.toStarSubalgebra → S.toStarSubalgebra}
    (hg : NormalMap P S g) (hf : NormalMap N P f) : NormalMap N S (g ∘ f) :=
  @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology P) (ultraweakTopology S) _ _ hg hf

private theorem hom_supported {A : Type*} [CStarAlgebra A] (N : VonNeumannAlgebra H)
    (q : N.toStarSubalgebra) (hq : IsStarProjection q)
    (f : A →⋆ₙₐ[ℂ] N.toStarSubalgebra) (hf : f 1 = q) (a : A) :
    embedding N q hq (compression N q hq (f a)) = f a := by
  rw [embedding_compression, ← hf, ← map_mul, ← map_mul, one_mul, mul_one]

set_option maxHeartbeats 900000 in
/-- A non-unital star homomorphism whose unit image is `q` is a unital
star homomorphism into the concrete projection corner `qNq`. -/
def supportedHomIntoCorner {A : Type*} [CStarAlgebra A] (N : VonNeumannAlgebra H)
    (q : N.toStarSubalgebra) (hq : IsStarProjection q)
    (f : A →⋆ₙₐ[ℂ] N.toStarSubalgebra) (hf : f 1 = q) :
    A →⋆ₐ[ℂ] (corner N q hq).toStarSubalgebra where
  toFun a := compression N q hq (f a)
  map_one' := by
    apply embedding_injective N q hq
    exact (hom_supported N q hq f hf 1).trans (hf.trans (embedding_unit N q hq).symm)
  map_zero' := by
    apply embedding_injective N q hq
    simpa only [map_zero] using hom_supported N q hq f hf 0
  map_add' a b := by
    apply embedding_injective N q hq
    rw [hom_supported N q hq f hf (a + b)]
    simp only [map_add, hom_supported N q hq f hf]
  map_mul' a b := by
    apply embedding_injective N q hq
    rw [hom_supported N q hq f hf (a * b)]
    simp only [map_mul, hom_supported N q hq f hf]
  commutes' r := by
    apply embedding_injective N q hq
    rw [hom_supported N q hq f hf, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, hf, embedding_unit]
  map_star' a := by
    apply embedding_injective N q hq
    rw [hom_supported N q hq f hf (star a)]
    simp only [map_star, hom_supported N q hq f hf]

@[simp]
theorem embedding_supportedHom {A : Type*} [CStarAlgebra A] (N : VonNeumannAlgebra H)
    (q : N.toStarSubalgebra) (hq : IsStarProjection q)
    (f : A →⋆ₙₐ[ℂ] N.toStarSubalgebra) (hf : f 1 = q) (a : A) :
    embedding N q hq (supportedHomIntoCorner N q hq f hf a) = f a :=
  hom_supported N q hq f hf a

theorem supportedHom_injective {A : Type*} [CStarAlgebra A] (N : VonNeumannAlgebra H)
    (q : N.toStarSubalgebra) (hq : IsStarProjection q)
    (f : A →⋆ₙₐ[ℂ] N.toStarSubalgebra) (hf : f 1 = q) (hi : Function.Injective f) :
    Function.Injective (supportedHomIntoCorner N q hq f hf) := by
  intro a b hab
  apply hi
  simpa only [embedding_supportedHom] using congrArg (embedding N q hq) hab

/-- Actual compression to the defining projection range is ultraweakly continuous. -/
theorem normal_compression (N : VonNeumannAlgebra H) (q : N.toStarSubalgebra)
    (hq : IsStarProjection q) : NormalMap N (corner N q hq) (compression N q hq) := by
  let D := definingProjection N q hq
  have hmem : ∀ a ∈ N, (toRange D).comp (a.comp (includeRange D)) ∈ corner N q hq :=
    fun a ha ↦ (compression N q hq ⟨a, ha⟩).property
  exact continuous_ultraweak_sandwich N (corner N q hq) (toRange D) (includeRange D) hmem

/-- A bundled Hilbert carrier lets the inducing space depend on the
selected coarse state. -/
structure HilbertCarrier where
  space : Type uK
  [normed : NormedAddCommGroup space]
  [innerProduct : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]

attribute [instance] HilbertCarrier.normed HilbertCarrier.innerProduct HilbertCarrier.complete

/-- The normal left action, as tested by the ambient weak operator topology. -/
def NormalLeftAction (N : VonNeumannAlgebra H) (V : HilbertCarrier.{max uH uJ})
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(V.space)) : Prop :=
  Continuous[ultraweakTopology N, inferInstance] (fun X : WOTCarrier N ↦
    ContinuousLinearMapWOT.ofCLM (L (wotToNorm N X)))

set_option maxHeartbeats 900000 in
/-- The exact logical interface for the modular support and spatial induction. -/
def HasSupportCornerModel (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (V : HilbertCarrier.{max uH uJ}) (L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(V.space))
    (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(V.space)) (ξ : V.space) : Prop :=
  ∃ s : N.toStarSubalgebra, ∃ hs : IsStarProjection s,
    ∃ R₀ : (corner N s hs).toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑((restrictCorner N s hs θ).GNS),
    θ (1 - s) = 0 ∧ HasModularEffectBound (restrictCorner N s hs θ) R₀ ∧
      ∀ p : P.toStarSubalgebra, IsStarProjection p →
        modularDiagonal (restrictCorner N s hs θ) R₀ (compression N s hs (j p)) =
          ‖block (L.comp j) R p ξ‖ ^ 2

/-- The remaining support-corner and induction package is for the fixed
state, independent of the later partition refinements. -/
structure FixedStateModel (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ) where
  carrier : HilbertCarrier.{max uH uJ}
  L : N.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(carrier.space)
  R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(carrier.space)
  commute : ∀ a b, Commute (L a) (R b)
  left_normal : NormalLeftAction N carrier L
  ξ : carrier.space
  support_corner : HasSupportCornerModel N P j θ carrier L R ξ

abbrev FixedStateModel.K {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra J}
    {j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra} {θ : N.toStarSubalgebra →ₚ[ℂ] ℂ}
    (U : FixedStateModel N P j θ) := U.carrier.space

/-- A model is required only for nonzero, normal positive functionals;
the coarse state is not an extra premise of the argument. -/
def HasFixedStateModels (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) : Prop :=
  ∀ θ : N.toStarSubalgebra →ₚ[ℂ] ℂ, Candidate2ConcreteNormalJordan.IsUltraweak N θ →
    0 < (θ 1).re → Nonempty (FixedStateModel N P j θ)

/-- Actual corner-central vector of the model selected for the coarse state. -/
structure CornerCentralWitness (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) where
  θ : N.toStarSubalgebra →ₚ[ℂ] ℂ
  model : FixedStateModel N P j θ
  p : P.toStarSubalgebra
  hp : IsStarProjection p
  v : model.K
  nonzero : v ≠ 0
  left_unit : model.L (j p) v = v
  right_unit : model.R (op p) v = v
  central : ∀ a : P.toStarSubalgebra, p * a * p = a → model.L (j a) v = model.R (op a) v

private theorem score_le_mass {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {I : Type*} [Fintype I] (b : I → A →ₚ[ℂ] ℂ) (θ : A →ₚ[ℂ] ℂ)
    (h : Candidate2DominatedGNS.DominatedBy (∑ i, b i) θ)
    (x : I → A) (hx : ∀ i, x i ≤ 1) : (∑ i, b i (x i)).re ≤ (θ 1).re := calc
  _ = ∑ i, (b i (x i)).re := map_sum Complex.reAddGroupHom _ Finset.univ
  _ ≤ ∑ i, (b i 1).re := Finset.sum_le_sum fun i _ ↦ (Complex.le_def.mp ((b i).monotone' (hx i))).1
  _ = ((∑ i, b i) 1).re := by rw [sum_apply]; exact (map_sum Complex.reAddGroupHom _ Finset.univ).symm
  _ ≤ _ := (Complex.le_def.mp (h 1 zero_le_one)).1

set_option maxHeartbeats 1000000 in
/-- The tested score selects one nonzero normal coarse functional and
forces a genuine nonzero central vector on a geometric corner. -/
theorem centralCorner_of_floor {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra J}
    (D : TestData N P) (hmodel : HasFixedStateModels N P D.j)
    {δ : ℝ} (hδ : δ < 1)
    (hfloor : ∀ r : P.toStarSubalgebra, 0 ≤ r → r ≤ 1 →
      r - algebraMap ℝ P.toStarSubalgebra δ ≤ D.T (D.j r)) :
    Nonempty (CornerCentralWitness N P D.j) := by
  obtain ⟨B, θ, hN, _, hscore⟩ := exists_uniform_tested_ensemble_half_floor D hδ hfloor
  have hmass : 0 < (θ 1).re := by
    obtain ⟨b, hb, hs⟩ := hscore B (Refines.refl B)
    have hle (i : B.I) : D.j (B.e i) ≤ 1 := by
      simpa only [map_one] using OrderHomClass.mono D.j
        (sub_nonneg.mp (B.projection i).one_sub_nonneg)
    exact (half_pos (sub_pos.mpr hδ)).trans
      (hs.trans_le (score_le_mass b θ hb (fun i ↦ D.j (B.e i)) hle))
  obtain ⟨U⟩ := hmodel θ hN hmass
  have hscore' (F : Partition P.toStarSubalgebra) (hF : Refines F B) :
      ∃ b : F.I → N.toStarSubalgebra →ₚ[ℂ] ℂ,
        Candidate2DominatedGNS.DominatedBy (∑ i, b i) θ ∧
          (1 - δ) / 2 ≤ (∑ i, b i (D.j (F.e i))).re := by
    obtain ⟨b, hb, hs⟩ := hscore F hF
    exact ⟨b, hb, hs.le⟩
  obtain ⟨s, hs, R₀, hnull, hmod, hdiag⟩ := U.support_corner
  obtain ⟨F, _, i, v, hv, hl, hr, hc⟩ := exists_central_corner_of_fixed_score
    N P D.j (U.L.comp D.j) U.R (fun a b ↦ U.commute (D.j a) b) U.ξ s hs θ
    hnull R₀ hmod hdiag B (half_pos (sub_pos.mpr hδ)) hscore'
  exact ⟨⟨θ, U, F.e i, F.projection i, v, hv, hl, hr, hc⟩⟩

/-- In the actual operator-defect setup the checked Hermitian
symmetrization and inclusion effect floor supply the geometric hypotheses. -/
theorem centralCorner_of_opDefect (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j)
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : ExpectationGap.Statement.boundedUnital T)
    (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.opDefect j hj T < 2)
    (hmodel : HasFixedStateModels N P j) :
    Nonempty (CornerCentralWitness N P j) := by
  let D : TestData N P :=
    ⟨j, Candidate2Hermitian.hermitianPart T, Candidate2Hermitian.hermitianPart_map_star T,
      continuous_ultraweak_hermitianPart N P T hTnormal, τ, hτ, hτ1, hτnorm⟩
  have hδ' : ExpectationGap.Statement.opDefect j hj T / 2 < 1 := by linarith
  exact centralCorner_of_floor D hmodel hδ' (ExpectationGap.Statement.inclusion_effect_floor j hj T hT)

section TraceCorner

variable {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra J}
  {j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra}

open Candidate2Corner Candidate2CornerFixed

namespace CornerCentralWitness

/-- The Hilbert corner fixed by the left and right copies of the projection. -/
def hilbertCut (W : CornerCentralWitness N P j) : HilbertProjection W.model.K :=
  cornerProjection (W.model.L.comp j) W.model.R (fun a b ↦ W.model.commute (j a) b) W.hp

/-- The plain vector from the pinch in its actual double-corner Hilbert space. -/
def rawCornerVector (W : CornerCentralWitness N P j) : W.hilbertCut.space :=
  ⟨W.v, (mem_corner_space_iff (W.model.L.comp j) W.model.R
    (fun a b ↦ W.model.commute (j a) b) W.hp W.v).mpr ⟨W.left_unit, W.right_unit⟩⟩

theorem rawCornerVector_ne_zero (W : CornerCentralWitness N P j) : W.rawCornerVector ≠ 0 := by
  intro h
  exact W.nonzero (congrArg Subtype.val h)

/-- A normalized witness, retaining both corner supports. -/
def unitCornerVector (W : CornerCentralWitness N P j) : W.hilbertCut.space :=
  (‖W.rawCornerVector‖⁻¹ : ℂ) • W.rawCornerVector

@[simp]
theorem norm_unitCornerVector (W : CornerCentralWitness N P j) : ‖W.unitCornerVector‖ = 1 :=
  norm_smul_inv_norm W.rawCornerVector_ne_zero

/-- The concrete smaller algebra cut by the geometric projection. -/
abbrev geometricCorner (W : CornerCentralWitness N P j) := corner P W.p W.hp

def leftRestricted (W : CornerCentralWitness N P j) :
    W.geometricCorner.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(W.hilbertCut.space) :=
  leftCorner (W.model.L.comp j) W.model.R (fun a b ↦ W.model.commute (j a) b) W.hp
    (embedding P W.p W.hp) (embedding_unit P W.p W.hp)

def rightRestricted (W : CornerCentralWitness N P j) :
    W.geometricCorner.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(W.hilbertCut.space) :=
  rightCorner (W.model.L.comp j) W.model.R (fun a b ↦ W.model.commute (j a) b) W.hp
    (embedding P W.p W.hp) (embedding_unit P W.p W.hp)

theorem restricted_commute (W : CornerCentralWitness N P j) :
    ∀ a b, Commute (W.leftRestricted a) (W.rightRestricted b) :=
  corner_actions_commute (W.model.L.comp j) W.model.R (fun a b ↦ W.model.commute (j a) b) W.hp
    (embedding P W.p W.hp) (embedding_unit P W.p W.hp)

/-- The normalized ambient vector is still central for every supported
element of the smaller algebra. -/
theorem normalized_central (W : CornerCentralWitness N P j) (a : P.toStarSubalgebra)
    (ha : W.p * a * W.p = a) :
    W.model.L (j a) W.unitCornerVector.val = W.model.R (op a) W.unitCornerVector.val := by
  change W.model.L (j a) ((‖W.rawCornerVector‖⁻¹ : ℂ) • W.v) =
    W.model.R (op a) ((‖W.rawCornerVector‖⁻¹ : ℂ) • W.v)
  rw [map_smul, map_smul, W.central a ha]

/-- The geometric corner vector is central for its unital restricted actions. -/
theorem restricted_central (W : CornerCentralWitness N P j) :
    CentralVector (StarAlgHom.id ℂ W.geometricCorner.toStarSubalgebra)
      W.leftRestricted W.rightRestricted W.unitCornerVector := by
  intro a
  apply Subtype.ext
  exact W.normalized_central (embedding P W.p W.hp a)
    ((mem_range_embedding_iff P W.p W.hp _).mp ⟨a, rfl⟩)

/-- The faithful-trace construction receives a genuine tracial vector in a
representation of the geometric corner, not a trace extended by zero on P. -/
theorem restricted_tracial (W : CornerCentralWitness N P j) :
    ∀ a b : W.geometricCorner.toStarSubalgebra,
      functional W.leftRestricted W.unitCornerVector (a * b) =
        functional W.leftRestricted W.unitCornerVector (b * a) := by
  intro a b
  exact functional_centralizes (StarAlgHom.id ℂ W.geometricCorner.toStarSubalgebra)
    W.leftRestricted W.rightRestricted W.unitCornerVector W.restricted_commute W.restricted_central b a

/-- Exact comparison between the corner coefficient and the original
normal left coefficient on the larger algebra. -/
theorem restricted_coefficient (W : CornerCentralWitness N P j) (a : W.geometricCorner.toStarSubalgebra) :
    functional W.leftRestricted W.unitCornerVector a =
      functional W.model.L W.unitCornerVector.val (j (embedding P W.p W.hp a)) := rfl

set_option maxHeartbeats 900000 in
/-- Normality of the geometric corner coefficient follows from the
normality of the actual inclusion and the induced left representation. -/
theorem restricted_normal (W : CornerCentralWitness N P j) (hj : NormalMap P N j) :
    NormalCoefficient W.geometricCorner W.leftRestricted W.unitCornerVector := by
  let C := W.geometricCorner
  have hN := functional_ultraweak N W.model.L W.unitCornerVector.val W.model.left_normal
  have he := continuous_corner_embedding P W.p W.hp
  have hP := @Continuous.comp _ _ _ (ultraweakTopology P) (ultraweakTopology N) inferInstance
    _ _ hN hj
  have hC := @Continuous.comp _ _ _ (ultraweakTopology C) (ultraweakTopology P) inferInstance
    _ _ hP he
  change Continuous[ultraweakTopology C, inferInstance] (fun T : WOTCarrier C ↦
    functional W.leftRestricted W.unitCornerVector (wotToNorm C T))
  simp only [W.restricted_coefficient]
  exact hC

end CornerCentralWitness

end TraceCorner

section LinkTrace

variable {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra J}
  {j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra}

open Candidate2CornerFixed

namespace CornerCentralWitness

variable (W : CornerCentralWitness N P j)

/-- A second, central cut inside the concrete geometric corner. -/
abbrev nestedCorner (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :=
  corner W.geometricCorner c hc

/-- The image in the larger algebra of the central trace support. -/
def liftCut (c : W.geometricCorner.toStarSubalgebra) : N.toStarSubalgebra :=
  j (embedding P W.p W.hp c)

theorem liftCut_projection {c : W.geometricCorner.toStarSubalgebra} (hc : IsStarProjection c) :
    IsStarProjection (W.liftCut c) := (hc.map (embedding P W.p W.hp)).map j

/-- The actual ambient corner containing the image of the smaller corner. -/
abbrev ambientCorner (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :=
  corner N (W.liftCut c) (W.liftCut_projection hc)

def nestedToAmbient (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    (W.nestedCorner c hc).toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra :=
  (j.toNonUnitalStarAlgHom.comp (embedding P W.p W.hp)).comp (embedding W.geometricCorner c hc)

@[simp]
theorem nestedToAmbient_apply (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c)
    (a : (W.nestedCorner c hc).toStarSubalgebra) :
    W.nestedToAmbient c hc a = j (embedding P W.p W.hp (embedding W.geometricCorner c hc a)) := rfl

@[simp]
theorem nestedToAmbient_one (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    W.nestedToAmbient c hc 1 = W.liftCut c := by
  rw [nestedToAmbient_apply, embedding_unit]
  rfl

/-- The geometric nested corner maps unitally into the actual ambient corner. -/
def nestedInclusion (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    (W.nestedCorner c hc).toStarSubalgebra →⋆ₐ[ℂ] (W.ambientCorner c hc).toStarSubalgebra :=
  supportedHomIntoCorner N (W.liftCut c) (W.liftCut_projection hc)
    (W.nestedToAmbient c hc) (W.nestedToAmbient_one c hc)

@[simp]
theorem embedding_nestedInclusion (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c)
    (a : (W.nestedCorner c hc).toStarSubalgebra) :
    embedding N (W.liftCut c) (W.liftCut_projection hc) (W.nestedInclusion c hc a) =
      W.nestedToAmbient c hc a := embedding_supportedHom _ _ _ _ _ _

theorem nestedInclusion_injective (hj : Function.Injective j)
    (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    Function.Injective (W.nestedInclusion c hc) :=
  supportedHom_injective _ _ _ _ _ (hj.comp
    ((embedding_injective P W.p W.hp).comp (embedding_injective W.geometricCorner c hc)))

set_option maxHeartbeats 1000000 in
theorem nestedInclusion_normal (hj : NormalMap P N j)
    (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    NormalMap (W.nestedCorner c hc) (W.ambientCorner c hc) (W.nestedInclusion c hc) := by
  let C := W.geometricCorner
  let Q := W.nestedCorner c hc
  let A := W.ambientCorner c hc
  have hI : NormalMap Q C (embedding C c hc) := continuous_corner_embedding C c hc
  have hE : NormalMap C P (embedding P W.p W.hp) := continuous_corner_embedding P W.p W.hp
  have hN : NormalMap Q N (W.nestedToAmbient c hc) := hj.comp (hE.comp hI)
  have hC : NormalMap N A (compression N (W.liftCut c) (W.liftCut_projection hc)) :=
    normal_compression N (W.liftCut c) (W.liftCut_projection hc)
  exact hC.comp hN

/-- The larger scalar functional is the very same normalized vector
coefficient, restricted to the concrete ambient corner. -/
def largerState (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    (W.ambientCorner c hc).toStarSubalgebra →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    (cornerCoefficient N (W.liftCut c) (W.liftCut_projection hc) W.model.L W.unitCornerVector.val)
    (fun _ ha ↦ cornerCoefficient_nonneg N _ _ W.model.L W.unitCornerVector.val ha)

/-- The smaller scalar functional is the trace localized in the
geometric corner representation. -/
def traceState (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    (W.nestedCorner c hc).toStarSubalgebra →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    (cornerCoefficient W.geometricCorner c hc W.leftRestricted W.unitCornerVector)
    (fun _ ha ↦ cornerCoefficient_nonneg W.geometricCorner c hc W.leftRestricted W.unitCornerVector ha)

@[simp]
theorem largerState_apply (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c)
    (a : (W.ambientCorner c hc).toStarSubalgebra) :
    W.largerState c hc a = functional W.model.L W.unitCornerVector.val
      (embedding N (W.liftCut c) (W.liftCut_projection hc) a) := rfl

@[simp]
theorem traceState_apply (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c)
    (a : (W.nestedCorner c hc).toStarSubalgebra) :
    W.traceState c hc a = functional W.leftRestricted W.unitCornerVector
      (embedding W.geometricCorner c hc a) := rfl

set_option maxHeartbeats 1000000 in
/-- Exact linkage: the faithful trace is the restriction, not a
separately chosen trace unrelated to the ambient scalar functional. -/
theorem largerState_restricts (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c)
    (a : (W.nestedCorner c hc).toStarSubalgebra) :
    W.largerState c hc (W.nestedInclusion c hc a) = W.traceState c hc a := by
  rw [largerState_apply, embedding_nestedInclusion]
  exact (W.restricted_coefficient (embedding W.geometricCorner c hc a)).symm

theorem largerState_normal (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) :
    Candidate2ConcreteNormalJordan.IsUltraweak (W.ambientCorner c hc) (W.largerState c hc) :=
  cornerCoefficient_normal N (W.liftCut c) (W.liftCut_projection hc) W.model.L W.unitCornerVector.val
    (functional_ultraweak N W.model.L W.unitCornerVector.val W.model.left_normal)

private theorem ambient_centralizes_at (a : P.toStarSubalgebra) (ha : W.p * a * W.p = a)
    (x : N.toStarSubalgebra) :
    functional W.model.L W.unitCornerVector.val (j a * x) =
      functional W.model.L W.unitCornerVector.val (x * j a) := by
  let z : W.model.K := W.unitCornerVector.val
  have hastar : W.p * star a * W.p = star a := by
    simpa only [star_mul, W.hp.isSelfAdjoint.star_eq, mul_assoc] using congrArg star ha
  simp only [functional_apply, map_mul, mul_apply_eq_comp]
  change ⟪z, W.model.L (j a) (W.model.L x z)⟫_ℂ =
    ⟪z, W.model.L x (W.model.L (j a) z)⟫_ℂ
  calc
    _ = ⟪W.model.L (j (star a)) z, W.model.L x z⟫_ℂ := by
      rw [map_star, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪W.model.R (op (star a)) z, W.model.L x z⟫_ℂ := by
      rw [W.normalized_central (star a) hastar]
    _ = ⟪z, W.model.R (op a) (W.model.L x z)⟫_ℂ := by
      change ⟪W.model.R (star (op a)) z, W.model.L x z⟫_ℂ = _
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by
      rw [W.normalized_central a ha]
      exact congrArg (fun Q : 𝓑(W.model.K) ↦ ⟪z, Q z⟫_ℂ) (W.model.commute x (op a)).eq.symm

/-- The original functional centralizes the actual nested inclusion. -/
theorem largerState_centralizes (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c)
    (a : (W.nestedCorner c hc).toStarSubalgebra) (x : (W.ambientCorner c hc).toStarSubalgebra) :
    W.largerState c hc (W.nestedInclusion c hc a * x) =
      W.largerState c hc (x * W.nestedInclusion c hc a) := by
  simp only [largerState_apply, map_mul, embedding_nestedInclusion, nestedToAmbient_apply]
  exact W.ambient_centralizes_at
    (embedding P W.p W.hp (embedding W.geometricCorner c hc a))
    ((mem_range_embedding_iff P W.p W.hp _).mp ⟨_, rfl⟩) _

end CornerCentralWitness

end LinkTrace

section LinkedPacket

variable {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra J}
  {j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra}

open Candidate2CornerFixed

set_option maxHeartbeats 1500000 in
/-- The smaller state's trace is faithful and exactly the restriction
of the normalized ambient state. This specification is made on the actual
nested corner and its concrete inclusion. -/
def CornerCentralWitness.LinkedTraceSpec (W : CornerCentralWitness N P j)
    (c : W.geometricCorner.toStarSubalgebra) (hc : IsStarProjection c) : Prop :=
  c ≠ 0 ∧ (∀ a : W.geometricCorner.toStarSubalgebra, Commute c a) ∧
  W.liftCut c ≠ 0 ∧ Function.Injective (W.nestedInclusion c hc) ∧
  NormalMap (W.nestedCorner c hc) (W.ambientCorner c hc) (W.nestedInclusion c hc) ∧
  W.traceState c hc 1 = 1 ∧
  (∀ a b : (W.nestedCorner c hc).toStarSubalgebra,
    W.traceState c hc (a * b) = W.traceState c hc (b * a)) ∧
  (∀ a : (W.nestedCorner c hc).toStarSubalgebra, W.traceState c hc (star a * a) = 0 → a = 0) ∧
  Candidate2ConcreteNormalJordan.IsUltraweak (W.nestedCorner c hc) (W.traceState c hc) ∧
  W.largerState c hc 1 = 1 ∧
  Candidate2ConcreteNormalJordan.IsUltraweak (W.ambientCorner c hc) (W.largerState c hc) ∧
  (∀ (a : (W.nestedCorner c hc).toStarSubalgebra) (x : (W.ambientCorner c hc).toStarSubalgebra),
    W.largerState c hc (W.nestedInclusion c hc a * x) =
      W.largerState c hc (x * W.nestedInclusion c hc a)) ∧
  ∀ a : (W.nestedCorner c hc).toStarSubalgebra,
    W.largerState c hc (W.nestedInclusion c hc a) = W.traceState c hc a

/-- Output passed to tracial GNS compression. The smaller corner trace is
faithful, tracial, and normalized. The larger normal state restricts to
that exact trace and centralizes the included corner. -/
structure LinkedTraceWitness (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) where
  W : CornerCentralWitness N P j
  c : W.geometricCorner.toStarSubalgebra
  hc : IsStarProjection c
  spec : W.LinkedTraceSpec c hc

set_option maxHeartbeats 1300000 in
/-- Use the verified trace-support construction on the true geometric
corner representation and preserve the ambient vector coefficient. -/
theorem linkedTrace_of_centralCorner (W : CornerCentralWitness N P j)
    (hj : Function.Injective j) (hjN : NormalMap P N j) :
    Nonempty (LinkedTraceWitness N P j) := by
  have hv : W.unitCornerVector ≠ 0 := by
    intro h
    have hz : ‖W.unitCornerVector‖ = 0 := norm_eq_zero.mpr h
    rw [W.norm_unitCornerVector] at hz
    exact one_ne_zero hz
  have hnorm := W.restricted_normal hjN
  obtain ⟨c, hc, hc0, hccomm, hcξ, hann⟩ := exists_central_support W.geometricCorner
    W.leftRestricted W.unitCornerVector hnorm hv W.restricted_tracial
  have hq0 : W.liftCut c ≠ 0 := by
    intro h
    apply hc0
    apply embedding_injective P W.p W.hp
    apply hj
    simpa only [map_zero, CornerCentralWitness.liftCut] using h
  have ht1 : W.traceState c hc 1 = 1 := by
    rw [W.traceState_apply, embedding_unit, functional_apply, hcξ, inner_self_eq_norm_sq_to_K,
      W.norm_unitCornerVector]
    norm_num
  have htT (a b : (W.nestedCorner c hc).toStarSubalgebra) :
      W.traceState c hc (a * b) = W.traceState c hc (b * a) := by
    simp only [W.traceState_apply, map_mul]
    exact W.restricted_tracial _ _
  have htF (a : (W.nestedCorner c hc).toStarSubalgebra) :
      W.traceState c hc (star a * a) = 0 → a = 0 :=
    cornerCoefficient_faithful W.geometricCorner c hc W.leftRestricted W.unitCornerVector hann a
  have htN : Candidate2ConcreteNormalJordan.IsUltraweak (W.nestedCorner c hc) (W.traceState c hc) :=
    cornerCoefficient_normal W.geometricCorner c hc W.leftRestricted W.unitCornerVector hnorm
  have hL1 : W.largerState c hc 1 = 1 := by
    have h := W.largerState_restricts c hc 1
    rwa [map_one, ht1] at h
  have hspec : W.LinkedTraceSpec c hc :=
    ⟨hc0, hccomm, hq0, W.nestedInclusion_injective hj c hc, W.nestedInclusion_normal hjN c hc,
      ht1, htT, htF, htN, hL1,
      W.largerState_normal c hc, W.largerState_centralizes c hc, W.largerState_restricts c hc⟩
  exact ⟨⟨W, c, hc, hspec⟩⟩

/-- Conditional finite-branch output for an actual normal unital tester
with defect less than two. The model provider is the one remaining input
from the support-corner modular/spatial construction at this stage. -/
theorem linkedTrace_of_normal_opDefect (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (hj : Function.Injective j) (hjN : NormalMap P N j)
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : ExpectationGap.Statement.boundedUnital T)
    (hTnormal : IsNormalTester N P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 1) (hτnorm : Candidate2ConcreteNormalJordan.IsUltraweak P τ)
    (hδ : ExpectationGap.Statement.opDefect j hj T < 2)
    (hmodel : HasFixedStateModels N P j) :
    Nonempty (LinkedTraceWitness N P j) := by
  obtain ⟨W⟩ := centralCorner_of_opDefect N P j hj T hT hTnormal τ hτ hτ1 hτnorm hδ hmodel
  exact linkedTrace_of_centralCorner W hj hjN

end LinkedPacket

end Candidate2FiniteBranch
