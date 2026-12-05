import FiniteBranchAssembly
import FaithfulCornerGNS
import SpatialCornerCut

/-! The nested corner of the trace packet is normally expected.
Both represented units are cut before the faithful central-vector theorem
is used; no identification of the nested corner with a single corner is assumed. -/
noncomputable section
open ContinuousLinearMap MulOpposite Set Topology
open scoped InnerProductSpace ComplexOrder

namespace Candidate2FiniteBranch
open Candidate2AlgebraCorner Candidate2CornerFixed Candidate2Corner
open Candidate2SpatialCut Candidate2CornerExpectation Candidate2FaithfulCornerGNS
open ExpectationGap.ConcreteVectorState

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

set_option maxHeartbeats 1000000 in
/-- WOT normality of a star representation upgrades to the square-summable
coefficient form of normality needed by faithful tracial compression. -/
theorem normalRepresentation_of_wot (M : VonNeumannAlgebra H)
    (L : M.toStarSubalgebra →⋆ₐ[ℂ] (U →L[ℂ] U))
    (hL : Continuous[ultraweakTopology M, inferInstance] (fun X : WOTCarrier M =>
      ContinuousLinearMapWOT.ofCLM (L (wotToNorm M X)))) :
    NormalRepresentation M L := by
  let A : VonNeumannAlgebra U :=
    ⟨⊤, Set.Subset.antisymm (fun _ _ => trivial) Set.subset_centralizer_centralizer⟩
  let l₀ : M.toStarSubalgebra →L[ℂ] (U →L[ℂ] U) := L.toAlgHom.toLinearMap.mkContinuous 1 (fun a => by
    change ‖L a‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le L a)
  let l : M.toStarSubalgebra →L[ℂ] A.toStarSubalgebra :=
    l₀.codRestrict A.toStarSubalgebra.toSubalgebra.toSubmodule (fun _ => trivial)
  have hB : Continuous fun X : Candidate2BoundedWOTScalar.UnitBall M =>
      ContinuousLinearMapWOT.ofCLM (l (wotToNorm M X.val)).val :=
    @Continuous.comp _ _ _ inferInstance (ultraweakTopology M) inferInstance _ _
      hL (Candidate2NormalGNS.continuous_ball_to_ultraweak M 1)
  have h := Candidate2BoundedWOTOperator.continuous_ultraweak_of_wotUnitBall_map M A l hB
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  intro x y
  exact (continuous_ultraweak_rng_iff A).mp h x y

set_option maxHeartbeats 2000000 in
theorem LinkedTraceWitness.exists_nested_normal_expectation
    {N : VonNeumannAlgebra H} {P : VonNeumannAlgebra K}
    {j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra}
    (D : LinkedTraceWitness N P j) :
    ∃ E : (D.W.ambientCorner D.c D.hc).toStarSubalgebra →L[ℂ]
        (D.W.nestedCorner D.c D.hc).toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation (D.W.nestedInclusion D.c D.hc) E ∧
        NormalMap (D.W.ambientCorner D.c D.hc) (D.W.nestedCorner D.c D.hc) E := by
  let W := D.W
  let c := D.c
  let hc := D.hc
  let A := W.ambientCorner c hc
  let B := W.nestedCorner c hc
  let i := W.nestedInclusion c hc
  let q := W.liftCut c
  let hq := W.liftCut_projection hc
  let e := embedding N q hq
  let b := (embedding P W.p W.hp).comp (embedding W.geometricCorner c hc)
  let f := W.model.L.toNonUnitalStarAlgHom.comp e
  let g := W.model.R.toNonUnitalStarAlgHom.comp (oppositeHom b)
  have hfg : ∀ a d, Commute (f a) (g d) := fun _ _ => W.model.commute _ _
  let L := jointLeft f g hfg
  let R := jointRight f g hfg
  let z : W.model.K := W.unitCornerVector.val
  obtain ⟨-, -, -, -, hi, -, -, hfaith, -, h1, -, -, -⟩ := D.spec
  have htotal : functional W.model.L z 1 = 1 := by
    rw [functional_one]
    change ((‖W.unitCornerVector‖ ^ 2 : ℝ) : ℂ) = 1
    rw [W.norm_unitCornerVector]; norm_num
  have hqmass : functional W.model.L z q = 1 := by
    change W.largerState c hc 1 = 1 at h1
    rw [W.largerState_apply, embedding_unit] at h1
    exact h1
  have hLq : W.model.L q z = z := by
    have hn := (functional_eq_zero_iff_projection N W.model.L z
      (q := 1 - q) hq.one_sub).mp (by rw [map_sub, htotal, hqmass, sub_self])
    change (W.model.L (1-q)) z = 0 at hn
    rw [map_sub, map_one, sub_apply, one_apply_eq_self, sub_eq_zero] at hn
    exact hn.symm
  have hsupp (x : W.geometricCorner.toStarSubalgebra) :
      W.p * embedding P W.p W.hp x * W.p = embedding P W.p W.hp x :=
    (mem_range_embedding_iff P W.p W.hp _).mp ⟨x, rfl⟩
  have hR1 : g 1 z = z := by
    change W.model.R (op (embedding P W.p W.hp (embedding W.geometricCorner c hc 1))) z = z
    rw [embedding_unit, ← W.normalized_central _ (hsupp c)]
    exact hLq
  have hF1 : f 1 z = z := by
    change W.model.L (embedding N q hq 1) z = z
    rwa [embedding_unit]
  let ξ : SupportSubspace (jointSupport f g) := ⟨z, mem_supportSubspace.mpr (by
    change f 1 (g 1 z) = z
    rw [hR1, hF1])⟩
  have hcent : CentralVector i L R ξ := by
    intro x
    apply Subtype.ext
    change W.model.L (e (i x)) z = W.model.R (op (b x)) z
    rw [show e (i x) = j (b x) from W.embedding_nestedInclusion c hc x]
    exact W.normalized_central _ (hsupp _)
  have hfaith' (x : B.toStarSubalgebra) :
      functional (L.comp i) ξ (star x * x) = 0 → x = 0 := by
    intro hx
    apply hfaith x
    rw [← W.largerState_restricts]
    exact hx
  have he : NormalMap A N e := continuous_corner_embedding N q hq
  have hraw := @Continuous.comp _ _ _ (ultraweakTopology A) (ultraweakTopology N) inferInstance _ _
    W.model.left_normal he
  have hL : Continuous[ultraweakTopology A, inferInstance] (fun X : WOTCarrier A =>
      ContinuousLinearMapWOT.ofCLM (L (wotToNorm A X))) := by
    let _ : TopologicalSpace (WOTCarrier A) := ultraweakTopology A
    apply ContinuousLinearMapWOT.continuous_iff.mpr
    intro x y
    exact ContinuousLinearMapWOT.continuous_inner_apply hraw x.val y.val
  exact exists_normal_expectation_of_faithful_central_normal_inclusion A B i hi L R ξ
    (normalRepresentation_of_wot A L hL) (commute_jointLeft_jointRight f g hfg) hcent hfaith'

end Candidate2FiniteBranch

#print axioms Candidate2FiniteBranch.normalRepresentation_of_wot
#print axioms Candidate2FiniteBranch.LinkedTraceWitness.exists_nested_normal_expectation

