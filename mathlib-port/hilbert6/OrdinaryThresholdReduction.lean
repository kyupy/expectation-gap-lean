import OrdinaryCornerDefectTransfer
import OrdinaryExpectationPullback
import OrdinaryUniversalEnvelope

/-!
# The ordinary threshold and dichotomy follow from their normal versions

The single analytic assumption is the strict threshold for normal unital
testers on concrete, normally embedded von Neumann algebras. The universal
state representation, both density statements, the central quotient,
the normal unital corner tester, and the ordinary expectation pulled back from
the concrete corner are all constructed. There are no hypotheses asserting that
a corner already admits a tester, that the tester is positive, or that a corner
expectation already exists.
-/
noncomputable section
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinaryThresholdReduction

open ConcreteVectorState OrdinaryLiftedDefect OrdinaryCornerInclusion OrdinaryCornerDefectTransfer
open OrdinaryCentralCorner OrdinaryUniversalEnvelope OrdinaryExpectationPullback OrdinaryScalarExtension
open Candidate2AlgebraCorner Candidate2FiniteBranch ExpectationGap.Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

universe u h v

/-- The still-separate analytic input, with the actual ultraweak topology.
Only this threshold, at the indicated defect, is assumed by the reductions below. -/
def NormalThreshold (t : Test) : Prop :=
  ∀ {H J : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    (X : VonNeumannAlgebra H) (C : VonNeumannAlgebra J)
    (ι : C.toStarSubalgebra →⋆ₐ[ℂ] X.toStarSubalgebra) (hι : Function.Injective ι),
    NormalMap C X ι → ∀ W : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra,
      NormalMap X C W → W 1 = 1 → t.defect ι hι W < 2 →
      ∃ E : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra, IsExpectation ι E ∧ NormalMap X C E

private theorem normal_concrete_inclusion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M R : VonNeumannAlgebra H} (h : R ≤ M) :
    NormalMap R M (StarSubalgebra.inclusion (show R.toStarSubalgebra ≤ M.toStarSubalgebra from h)) := by
  let _ : TopologicalSpace (WOTCarrier R) := ultraweakTopology R
  apply (continuous_ultraweak_rng_iff M).mpr
  intro x y
  exact continuous_ultraweakCoeff R x y

abbrev literalInclusion {I : Type*} [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] (C X : VonNeumannAlgebra I) (hle : C ≤ X) :
    C.toStarSubalgebra →⋆ₐ[ℂ] X.toStarSubalgebra :=
  StarSubalgebra.inclusion (fun _ hx => hle hx)

variable {H : Type h} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem literalInjective (C X : VonNeumannAlgebra H) (hle : C ≤ X) :
    Function.Injective (literalInclusion C X hle) :=
  fun _ _ hxy => Subtype.ext (congrArg (fun z : X.toStarSubalgebra => z.val) hxy)

/-- It suffices to solve the single same-H corners arising from actual subalgebras. -/
def CornerCriterion (t : Test) : Prop :=
  ∀ {I : Type h} [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (M R : VonNeumannAlgebra I) (hRM : R ≤ M) (e : R.toStarSubalgebra) (he : IsStarProjection e),
    let i := literalInclusion R M hRM
    let X := corner M (i e) (he.map i)
    let C := corner R e he
    let jC := cornerInclusion M R i e he
    ∀ (W : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra), NormalMap X C W → W 1 = 1 →
      t.defect jC (cornerInclusion_injective M R i e he (literalInjective R M hRM)) W < 2 →
      ∃ E : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra, IsExpectation jC E

theorem criterion_of_normal (t : Test) (hN : NormalThreshold.{h} t) : CornerCriterion.{h} t := by
  intro I _ _ _ M R hRM e he i X C jC W hW hW1 hd
  have hi := literalInjective R M hRM
  have hn : NormalMap R M i := normal_concrete_inclusion (M := M) (R := R) hRM
  have hE := hN (corner M (i e) (he.map i)) (corner R e he) jC
    (cornerInclusion_injective M R i e he hi) (cornerInclusion_normal M R i e he hn)
    W hW hW1 hd
  exact ⟨hE.choose, hE.choose_spec.1⟩

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 1600000 in
private theorem threshold_of_envelope (t : Test) (hN : CornerCriterion.{h} t)
    (M R : VonNeumannAlgebra H) (hRM : R ≤ M) (P : VonNeumannAlgebra K)
    (πA : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπA : Function.Injective πA)
    (hDM : WOTBallDense M πA) (hSM : RealizesStates M πA)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (πP : P.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra)
    (hag : ∀ x, literalInclusion R M hRM (πP x) = πA (j x)) (hDR : WOTBallDense R πP)
    (ρ : R.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra)
    (hr : ∀ x, ρ (πP x) = x) (hsur : Function.Surjective ρ) (hnρ : NormalMap R P ρ)
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) (hd : t.defect j hj T < 2) :
    ∃ E : A →L[ℂ] P.toStarSubalgebra, IsExpectation j E := by
  let i := literalInclusion R M hRM
  have hi := literalInjective R M hRM
  have hn : NormalMap R M i := normal_concrete_inclusion (M := M) (R := R) hRM
  obtain ⟨e, he, hcentral, hρe, k, hk, _hisom⟩ :=
    exists_corner_equiv_of_normal_surjection R P ρ hnρ hsur
  obtain ⟨W, hWN, hW1, hWdef⟩ :=
    exists_normal_corner_tester_with_defect_le (A := A) (H := H) (K := K) t M R P
      πA hπA hDM hSM i hi hn j hj πP hag hDR ρ hr e he hρe k hk T hT
  obtain ⟨E, hE⟩ := hN M R hRM e he W hWN hW1 (hWdef.trans_lt hd)
  exact exists_expectation_of_concrete_corner M P πA hπA j (i e) (he.map i)
    (imageProjection_commutes M R i e P πA j πP hag hcentral) (corner R e he) k
    (cornerInclusion M R i e he)
    (cornerInclusion_agreement M R i e he P πA j πP hag ρ hr hρe k hk)
    E hE

set_option maxHeartbeats 1800000 in
theorem ordinary_threshold_of_corner_criterion (t : Test) (hN : CornerCriterion.{u} t)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) (hd : t.defect j hj T < 2) :
    ∃ E : A →L[ℂ] P.toStarSubalgebra, IsExpectation j E := by
  have h := transferData j hj
  obtain ⟨ρ, hr, hsur, hn⟩ := exists_normal_quotient_from_universal P j hj
  exact threshold_of_envelope t hN (outer A) (inner j) h.inner_le P (outerRep A) h.outer_injective
    h.outer_density h.outer_states j hj (innerRep j) h.inclusion_square h.inner_density
    ρ hr hsur hn T hT hd

theorem ordinary_threshold_of_normal (t : Test) (hN : NormalThreshold.{u} t)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) (hd : t.defect j hj T < 2) :
    ∃ E : A →L[ℂ] P.toStarSubalgebra, IsExpectation j E :=
  ordinary_threshold_of_corner_criterion t (criterion_of_normal t hN) P j hj T hT hd

set_option maxHeartbeats 1400000 in
/-- The normal operator-norm threshold suffices for the ordinary operator-norm
dichotomy, including attainment of the endpoint. -/
theorem ordinary_op_dichotomy_of_normal (hN : NormalThreshold.{u} .op)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    HasDichotomy j (opDefect j hj) (fun _ => True) := by
  obtain ⟨T₀, h₀, _, hb⟩ := exists_boundedUnital_contractive_opDefect_le_two j hj
  refine assemble_opDefect_dichotomy (fun _ => True) ?_ T₀ h₀ trivial hb
  intro T hT _ hd
  obtain ⟨E, hE⟩ := ordinary_threshold_of_normal .op hN P j hj T hT hd
  exact ⟨E, hE, trivial⟩

set_option maxHeartbeats 1400000 in
/-- The normal symmetry-only threshold suffices for the ordinary symmetry-only
dichotomy, including attainment. No complex defect bound is assumed. -/
theorem ordinary_sym_dichotomy_of_normal (hN : NormalThreshold.{u} .sym)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    HasDichotomy j (symDefect j) (fun _ => True) := by
  obtain ⟨T₀, h₀, _, hb⟩ := exists_boundedUnital_contractive_opDefect_le_two j hj
  refine assemble_symDefect_dichotomy (fun _ => True) ?_ T₀ h₀ trivial hb
  intro T hT _ hd
  obtain ⟨E, hE⟩ := ordinary_threshold_of_normal .sym hN P j hj T hT hd
  exact ⟨E, hE, trivial⟩

end ExpectationGap.OrdinaryThresholdReduction
