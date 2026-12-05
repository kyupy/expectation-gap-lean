import ProperlyInfiniteFaithfulExpectation
import LiteralCornerTester
import FiniteCornersHaveNormalTrace

/-! A single ambient normal tester gives the actual bimodule retraction
on every literal properly infinite cut; a faithful state upgrades it
on that same cut, independently of global central-carrier gluing. -/
noncomputable section
namespace ExpectationGap.MixedProperTester
open Candidate2AlgebraCorner Candidate2FiniteBranch DistinctEntryNormality ProperlyInfiniteBimoduleRetraction
open ConcreteVectorState Statement LiteralCornerInclusion LiteralCornerTester SigmaFiniteProjectionCorner
open scoped Topology ComplexOrder
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N)
  (q : P.toStarSubalgebra) (hq : IsStarProjection q)
local notation "i" => originalInclusion P N hPN
local notation "C" => corner P q hq
local notation "X" => corner N (i q) (hq.map i)
local notation "j" => originalInclusion C X (literal_corner_le P N hPN q hq)
set_option maxHeartbeats 500000

theorem retraction_on_proper_cut
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : boundedUnital T) (hTN : IsUltraweaklyContinuous P N T) (hd : symDefect i T < 2)
    (u v : (C).toStarSubalgebra) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    HasNormalHermitianRetraction C X (literal_corner_le P N hPN q hq) := by
  have h := exists_literal_corner_tester_of_symDefect P N hPN q hq T hT hTN
  exact retraction_of_symDefect_lt_two C X (literal_corner_le P N hPN q hq) h.choose h.choose_spec.1
    h.choose_spec.2.1 (h.choose_spec.2.2.trans_lt hd) u v hu hv hvu

theorem expectation_on_faithful_proper_cut
    (hφ : HasFaithfulNormalState C) (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : boundedUnital T) (hTN : IsUltraweaklyContinuous P N T) (hd : symDefect i T < 2)
    (u v : (C).toStarSubalgebra) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    ∃ E : (X).toStarSubalgebra →L[ℂ] (C).toStarSubalgebra, IsExpectation j E ∧ NormalMap X C E := by
  let φ := hφ.choose
  have h := hφ.choose_spec
  exact ProperlyInfiniteFaithfulExpectation.exists_of_retraction C X (literal_corner_le P N hPN q hq)
    φ h.2.1 h.2.2 (h.1.trans_ne one_ne_zero) (retraction_on_proper_cut P N hPN q hq T hT hTN hd u v hu hv hvu)

end ExpectationGap.MixedProperTester
