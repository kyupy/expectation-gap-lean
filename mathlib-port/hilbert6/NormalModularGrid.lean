import FiniteBranchAssembly
import SpatialModularPair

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

private def opHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (h : A →⋆ₐ[ℂ] B) :
    Aᵐᵒᵖ →⋆ₐ[ℂ] Bᵐᵒᵖ where
  toFun a := op (h (unop a))
  map_zero' := congrArg op (map_zero h)
  map_one' := congrArg op (map_one h)
  map_add' a b := congrArg op (map_add h (unop a) (unop b))
  map_mul' a b := congrArg op (map_mul h (unop b) (unop a))
  commutes' t := congrArg op (AlgHomClass.commutes h t)
  map_star' a := congrArg op (map_star h (unop a))

@[instance_reducible] private def liftedInner (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℂ (ULift.{v} E) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

set_option maxHeartbeats 1000000 in
theorem liftGridPair {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (L : N.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X))
    (R : N.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] (X →L[ℂ] X))
    (ξ : X) (hc : ∀ a b, Commute (L a) (R b))
    (hn : Continuous[ultraweakTopology N, inferInstance] (fun T : WOTCarrier N =>
       ContinuousLinearMapWOT.ofCLM (L (wotToNorm N T)))) :
    ∃ V : HilbertCarrier.{max u v},
    ∃ LL : N.toStarSubalgebra →⋆ₐ[ℂ] (V.space →L[ℂ] V.space),
    ∃ RR : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] (V.space →L[ℂ] V.space),
    ∃ y : V.space, (∀ a b, Commute (LL a) (RR b)) ∧ NormalLeftAction N V LL ∧
      ∀ p : P.toStarSubalgebra,
        ‖Candidate2Refinement.block (LL.comp j) RR p y‖ ^ 2 =
          ‖L (j p) (R (op (j p)) ξ)‖ ^ 2 := by
  let _ : InnerProductSpace ℂ (ULift.{v} X) := liftedInner X
  let U : X ≃ₗᵢ[ℂ] ULift.{v} X := (LinearIsometryEquiv.ulift ℂ X).symm
  let V : HilbertCarrier.{max u v} := ⟨ULift.{v} X⟩
  let LL := U.conjStarAlgEquiv.toStarAlgHom.comp L
  let RR := U.conjStarAlgEquiv.toStarAlgHom.comp (R.comp (opHom j))
  refine ⟨V, LL, RR, U ξ, fun a b => (hc a (opHom j b)).map U.conjStarAlgEquiv, ?_, ?_⟩
  · let _ : TopologicalSpace (WOTCarrier N) := ultraweakTopology N
    apply ContinuousLinearMapWOT.continuous_iff.mpr
    intro x y
    exact ContinuousLinearMapWOT.continuous_inner_apply hn (U.symm x) (U.symm y)
  · intro p
    exact congrArg (· ^ 2) (U.norm_map (L (j p) (R (op (j p)) ξ)))

section Grid
variable {I : Type*} {P : Type*} [Ring P] [StarRing P] [Algebra ℂ P]
set_option maxHeartbeats 1000000 in
theorem normalGridPair (N : VonNeumannAlgebra K)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (π : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (π a) (antiunitaryConj J (star (π b))))
    (F : N.toStarSubalgebra →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (hFn : ∀ a, ‖F a‖ ≤ ‖a‖)
    (hFcont : Continuous (fun X : Candidate2BoundedWOTScalar.UnitBall N =>
      ContinuousLinearMapWOT.ofCLM (F (wotToNorm N X.val))))
    (hblock : ∀ a i j, block (F a) i j ∈ Set.range π)
    (hF : ∀ i j, i ≠ j → block (F 1) i j = 0)
    (i₀ : I) (Ω : H) (hF1 : block (F 1) i₀ i₀ = 1) :
    ∃ Q : Grid I I H →L[ℂ] Grid I I H,
    ∃ L : N.toStarSubalgebra →⋆ₐ[ℂ] (SupportSubspace Q →L[ℂ] SupportSubspace Q),
    ∃ R : N.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] (SupportSubspace Q →L[ℂ] SupportSubspace Q),
    ∃ ξ : SupportSubspace Q,
      Continuous[ultraweakTopology N, inferInstance] (fun X : WOTCarrier N =>
        ContinuousLinearMapWOT.ofCLM (L (wotToNorm N X))) ∧
      (∀ a b, Commute (L a) (R b)) ∧ ‖ξ‖ = ‖Ω‖ ∧
      ∀ a, IsStarProjection a →
        ‖L a (R (MulOpposite.op a) ξ)‖ ^ 2 =
          (⟪block (F a) i₀ i₀ Ω, antiunitaryConj J (star (block (F a) i₀ i₀)) Ω⟫_ℂ).re := by
  let G := oppositeMatrixAction J hJ F
  have hG := oppositeMatrixAction_unit_offDiagonal J hJ F hF
  let d := fun i => block (F 1) i i
  let e := fun i => block (G 1) i i
  have hd : ∀ i, IsStarProjection (d i) := isStarProjection_diagonal_block _ (isStarProjection_unit F) hF
  have he : ∀ i, IsStarProjection (e i) := isStarProjection_diagonal_block _ (isStarProjection_unit G) hG
  have hf1 : F 1 = diagonalProjection d hd := diagonal_eq_of_offDiagonal _ (isStarProjection_unit F) hF
  have hg1 : G 1 = diagonalProjection e he := diagonal_eq_of_offDiagonal _ (isStarProjection_unit G) hG
  have hi : d i₀ Ω = Ω := by change block (F 1) i₀ i₀ Ω = Ω; rw [hF1]; rfl
  have hj : e i₀ Ω = Ω := by
    change block (G 1) i₀ i₀ Ω = Ω
    rw [oppositeMatrixAction_unit_anchor J hJ F i₀ hF1]
    rfl
  have hc := commute_blocks_oppositeMatrixAction J hJ π hcomm F hblock
  let f := gridLeft (J := I) F
  let g := gridRight (I := I) G
  have hfg := commute_gridLeft_gridRight F G hc
  let ξ := supportedAnchor F G d e hd he hf1 hg1 i₀ i₀ Ω hi hj
  refine ⟨jointSupport f g, jointLeft f g hfg, jointRight f g hfg, ξ,
    ?_, commute_jointLeft_jointRight f g hfg, ?_, ?_⟩
  · let _ : TopologicalSpace (WOTCarrier N) := ultraweakTopology N
    apply ContinuousLinearMapWOT.continuous_iff.mpr
    intro x y
    exact Candidate2SpatialCornerNormality.normal_jointLeft_coefficient N F G hc hFn hFcont x y
  · exact norm_anchor i₀ i₀ Ω
  · intro a ha
    have hb : IsStarProjection (MulOpposite.op a) := by
      constructor
      · exact congrArg MulOpposite.op ha.isIdempotentElem.eq
      · exact congrArg MulOpposite.op ha.isSelfAdjoint.star_eq
    have h := norm_sq_joint_grid_anchor F G hc d e hd he hf1 hg1 i₀ i₀ Ω hi hj a
      (MulOpposite.op a) ha hb
    change ‖jointLeft f g hfg a (jointRight f g hfg (MulOpposite.op a) ξ)‖ ^ 2 =
      (⟪block (F a) i₀ i₀ Ω, block (G (MulOpposite.op a)) i₀ i₀ Ω⟫_ℂ).re at h
    rw [block_oppositeMatrixAction] at h
    exact h

end Grid


end Candidate2MathlibGNS
#print axioms Candidate2MathlibGNS.liftGridPair
#print axioms Candidate2MathlibGNS.normalGridPair
