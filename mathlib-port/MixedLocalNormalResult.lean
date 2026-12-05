import MixedFiniteTester
import MixedProperSubcut
import NestedExpectedBelow

/-! A single actual ambient tester yields an expected nonzero subprojection
below each nonzero residual projection, locally through both geometric cases. -/
noncomputable section
open scoped Topology ComplexOrder
namespace ExpectationGap.MixedLocalNormalResult
open Candidate2AlgebraCorner Candidate2FiniteBranch ConcreteVectorState Statement
open MixedLocalSubcuts MixedExpectedCutGeometry MixedCornerExpectation LiteralCornerInclusion

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 950000

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N)
local notation "i" => originalInclusion P N hPN

/-- Both branches return a subcut, then use the same proven nested-corner
flattening. No guessed central decomposition or expectation is supplied. -/
theorem below_of_symDefect (hTrace : FiniteCornersHaveNormalTrace P)
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T)
    (hd : symDefect i T < 2) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hz0 : z ≠ 0) :
    ExpectedBelow N P i z := by
  apply below_all_of_subcases N P i _ _ z hz hz0
  · intro q hq hfin hσ
    exact NestedExpectedBelow.flatten N P i q hq
      (MixedFiniteTester.expected_nested_in_finite_cut P N hPN q hq T hT hTN hd hTrace hfin hσ)
  · intro q hq hq0 u v hu hv hvu
    exact NestedExpectedBelow.flatten N P i q hq
      (MixedProperSubcut.expected_nested_in_proper_cut P N hPN q hq hq0 T hT hTN hd u v hu hv hvu)
end ExpectationGap.MixedLocalNormalResult
