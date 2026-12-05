import FiniteSingleCutBridge
import LiteralCornerTester
import FiniteCornersHaveNormalTrace

/-! The mixed ambient tester, restricted to an actual finite σ-finite
cut, yields a smaller expected cut by the verified finite theorem. -/
noncomputable section
namespace ExpectationGap.MixedFiniteTester
open Candidate2AlgebraCorner Candidate2FiniteBranch ConcreteVectorState Statement
open LiteralCornerInclusion LiteralCornerTester SigmaFiniteProjectionCorner InfiniteProjectionCorner
open MixedCornerExpectation
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N) (q : P.toStarSubalgebra) (hq : IsStarProjection q)
local notation "i" => originalInclusion P N hPN
local notation "C" => corner P q hq
local notation "X" => corner N (i q) (hq.map i)
local notation "j" => originalInclusion C X (literal_corner_le P N hPN q hq)
local notation "k" => Candidate2FlattenedCorner.cornerInclusion N P i q hq

set_option maxHeartbeats 600000
/-- Exact ambient finite input: traciality, ultraweak continuity, and
geometric finiteness enter only through the single finite-trace premise. -/
theorem expected_nested_in_finite_cut
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T)
    (hd : symDefect i T < 2) (hTrace : FiniteCornersHaveNormalTrace P) (hfin : IsFinite P q.val)
    (hσ : HasFaithfulNormalState C) :
    MixedLocalSubcuts.SomeExpected X C k := by
  have htr := hTrace q hq hfin hσ
  have hw := exists_literal_corner_tester_of_symDefect P N hPN q hq T hT hTN
  let W := hw.choose
  have hk : Function.Injective k := OrdinaryCornerInclusion.cornerInclusion_injective N P i q hq
    (StarSubalgebra.inclusion_injective _)
  have hn : NormalMap C X k := OrdinaryCornerInclusion.cornerInclusion_normal N P i q hq
    (inclusion_normal P N hPN)
  have he : k = j := cornerInclusion_eq_literal P N hPN q hq
  have hD : symDefect k W < 2 := (congrArg (fun f => symDefect f W) he).trans_lt
    (hw.choose_spec.2.2.trans_lt hd)
  exact FiniteSingleCutBridge.some_expected X C k hk hn W
    hw.choose_spec.1 hw.choose_spec.2.1 htr.choose htr.choose_spec.1 htr.choose_spec.2.1
    htr.choose_spec.2.2 hD

end ExpectationGap.MixedFiniteTester
