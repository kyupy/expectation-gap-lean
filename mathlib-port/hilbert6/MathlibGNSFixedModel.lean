import MathlibGNSTomitaClosure
import NormalModularGrid
import ConcreteSpatialLeft

/-! Construct the fixed state model with normal left action. All refinements
share the same GNS space, modular conjugation and anchored grid vector. -/
noncomputable section
open ContinuousLinearMap MulOpposite Set Topology
open scoped InnerProductSpace ComplexOrder
namespace Candidate2MathlibGNS
open Candidate2AlgebraCorner Candidate2FinitePullback Candidate2FiniteBranch
open Candidate2Induced Candidate2SingleAxisAction Candidate2SpatialCut Candidate2SpatialRight
open Candidate2SpatialModularPair Candidate2DominatedGNS ExpectationGap.ConcreteVectorState

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

universe u v
variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 500000 in
private theorem gridPacket {I X A : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [Ring A] [StarRing A] [Algebra ℂ A]
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (J : X ≃ₗᵢ⋆[ℂ] X) (hJ : Function.Involutive J) (π : A →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hcomm : ∀ a b, Commute (π a) (antiunitaryConj J (star (π b))))
    (F : N.toStarSubalgebra →⋆ₙₐ[ℂ] (Family I X →L[ℂ] Family I X))
    (hFn : ∀ a, ‖F a‖ ≤ ‖a‖)
    (hFcont : Continuous fun T : Candidate2BoundedWOTScalar.UnitBall N =>
      ContinuousLinearMapWOT.ofCLM (F (wotToNorm N T.val)))
    (hblock : ∀ a i k, block (F a) i k ∈ Set.range π)
    (hoff : ∀ i k, i ≠ k → block (F 1) i k = 0)
    (i : I) (Ω : X) (hF1 : block (F 1) i i = 1) :
    ∃ V : HilbertCarrier.{max u v},
    ∃ LL : N.toStarSubalgebra →⋆ₐ[ℂ] (V.space →L[ℂ] V.space),
    ∃ RR : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] (V.space →L[ℂ] V.space),
    ∃ y : V.space, (∀ a b, Commute (LL a) (RR b)) ∧ NormalLeftAction N V LL ∧
      ∀ p : P.toStarSubalgebra, IsStarProjection p →
        ‖Candidate2Refinement.block (LL.comp j) RR p y‖ ^ 2 =
          (⟪block (F (j p)) i i Ω, antiunitaryConj J (star (block (F (j p)) i i)) Ω⟫_ℂ).re := by
  obtain ⟨Q,L,R,ξ,hL,hc,-,hd⟩ :=
    normalGridPair (I := I) (P := A) N J hJ π hcomm F hFn hFcont hblock hoff i Ω hF1
  obtain ⟨V,LL,RR,y,hh,hn,hb⟩ := liftGridPair (X := SupportSubspace Q) N P j L R ξ hc hL
  exact ⟨V, LL, RR, y, hh, hn, fun p hp => (hb p).trans (hd (j p) (hp.map j))⟩

set_option maxHeartbeats 3500000 in
/-- There is no pending modular hypothesis on the selected normal functional. -/
theorem fixedStateModels (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) : HasFixedStateModels N P j := by
  classical
  intro θ hθ hmass
  obtain ⟨s, hs, hs0, hn, _, hf⟩ :=
    ExpectationGap.NormalCoefficientSupport.exists_positive_support N θ hθ hmass
  let M := corner N s hs
  let ω := restrictCorner N s hs θ
  have hω : Candidate2ConcreteNormalJordan.IsUltraweak M ω :=
    @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology N) inferInstance _ _
      hθ (Candidate2CornerFixed.continuous_corner_embedding N s hs)
  let π := ω.gnsStarAlgHom
  let Ω := cyclicVector ω
  obtain ⟨J, hJ, hcomm, hmod⟩ := concreteTomita M ω hω hf
  have hval : s.val ≠ 0 := fun h => hs0 (Subtype.ext h)
  obtain ⟨I, i, hiM, F, -, hFn, hentry, hoff, hanchor, hFcont⟩ :=
    Candidate2ConcreteSpatialLeft.exists_concrete_spatial_left N s hs hval π Ω
      (faithful_rep ω hf) (dense_cyclicVector_orbit ω)
      (Candidate2ScalarJordan.toPositiveContinuous ω).toContinuousLinearMap hω (vector_value ω)
  have hFrange : ∀ a k l, block (F a) k l ∈ Set.range π :=
    fun a k l => ⟨_, (hentry a k l).symm⟩
  have hcompression1 : compression N s hs 1 = 1 := by
    apply embedding_injective N s hs
    rw [embedding_compression, embedding_unit, mul_one, hs.isIdempotentElem.eq]
  have hF1 : block (F 1) i i = 1 :=
    (hanchor 1).trans ((congrArg π hcompression1).trans (map_one π))
  obtain ⟨V, LL, RR, y, hcommute, hnormal, hblock⟩ :=
    gridPacket (I := ↥I) (X := ω.GNS) (A := M.toStarSubalgebra)
      N P j J hJ π hcomm F hFn hFcont hFrange hoff i Ω hF1
  refine ⟨⟨V, LL, RR, hcommute, hnormal, y, s, hs, rightAction J hJ π, hn, hmod, ?_⟩⟩
  intro p hp
  let a := j p
  have he := congrArg (fun T : ω.GNS →L[ℂ] ω.GNS =>
    (⟪T Ω, antiunitaryConj J (star T) Ω⟫_ℂ).re) (hanchor a)
  change (⟪π (compression N s hs a) Ω, antiunitaryConj J (star (π (compression N s hs a))) Ω⟫_ℂ).re =
    ‖Candidate2Refinement.block (LL.comp j) RR p y‖ ^ 2
  exact ((hblock p hp).trans he).symm

end Candidate2MathlibGNS

#print axioms Candidate2MathlibGNS.fixedStateModels
