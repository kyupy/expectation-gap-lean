import MixedLocalSubcuts
import MixedProperTester
import ProperlyInfiniteLocalExpectation

/-! Use local properly-infinite extraction, not a global expectation on
the entire outer corner. Change inclusions *before* choosing the inner
projection, so the two dependent inner Hilbert spaces are never identified. -/
noncomputable section
namespace ExpectationGap.MixedProperSubcut
open Candidate2AlgebraCorner Candidate2FiniteBranch ConcreteVectorState DistinctEntryNormality
open MixedLocalSubcuts MixedExpectedCutGeometry LiteralCornerInclusion LiteralCornerTester Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N) (q : P.toStarSubalgebra) (hq : IsStarProjection q)
local notation "i" => originalInclusion P N hPN
local notation "C" => corner P q hq
local notation "X" => corner N (i q) (hq.map i)
local notation "j" => originalInclusion C X (literal_corner_le P N hPN q hq)
local notation "k" => OrdinaryCornerInclusion.cornerInclusion N P i q hq

set_option maxHeartbeats 650000
theorem expected_nested_in_proper_cut (hq0 : q ≠ 0)
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T)
    (hd : symDefect i T < 2)
    (u v : (C).toStarSubalgebra) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    SomeExpected X C k := by
  have hU := MixedProperTester.retraction_on_proper_cut P N hPN q hq T hT hTN hd u v hu hv hvu
  have hsub := ProperlyInfiniteLocalExpectation.below_of_retraction C X (literal_corner_le P N hPN q hq)
    hU 1 (IsStarProjection.one _) (unit_ne_zero P q hq hq0)
  have h := some_of_below X C j 1 hsub
  exact (congrArg (SomeExpected X C) (cornerInclusion_eq_literal P N hPN q hq)).mpr h
end ExpectationGap.MixedProperSubcut
