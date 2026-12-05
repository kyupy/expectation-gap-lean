import CentralCarrierGlobalAssembly
import MixedLocalNormalResult
import NormalEndpointUpper

/-! Actual mixed normal expectation gap for a literal concrete inclusion.
The finite normal-trace existence premise is explicit; no global type or
σ-finiteness assumption is used. -/
noncomputable section
open scoped Topology ComplexOrder
namespace ExpectationGap.MixedCornerExpectation
open Candidate2FiniteBranch DistinctEntryNormality ConcreteVectorState Statement
open CarrierGlobalAssembly LiteralCornerInclusion
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N)
local notation "i" => originalInclusion P N hPN
local notation "TType" => N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra
local notation "hi" => StarSubalgebra.inclusion_injective (fun _ hx => hPN hx)
set_option maxHeartbeats 550000

/-- Strict symmetry defect in the genuine ultraweak-continuous tester class. -/
theorem exists_normal_expectation_of_symDefect_lt_two
    (hTrace : FiniteCornersHaveNormalTrace P) (T : TType) (hT : boundedUnital T)
    (hTN : IsUltraweaklyContinuous P N T) (hd : symDefect i T < 2) :
    ∃ E : TType, IsExpectation i E ∧ IsUltraweaklyContinuous P N E :=
  exists_normal_expectation_of_local_corners N P i (inclusion_normal P N hPN) (fun z hz hz0 _ =>
    MixedLocalNormalResult.below_of_symDefect P N hPN hTrace T hT hTN hd z hz hz0)

/-- Strict full complex operator defect implies the same conclusion because
all symmetries are contractions. -/
theorem exists_normal_expectation_of_opDefect_lt_two
    (hTrace : FiniteCornersHaveNormalTrace P) (T : TType) (hT : boundedUnital T)
    (hTN : IsUltraweaklyContinuous P N T) (hd : opDefect i hi T < 2) :
    ∃ E : TType, IsExpectation i E ∧ IsUltraweaklyContinuous P N E :=
  exists_normal_expectation_of_symDefect_lt_two P N hPN hTrace T hT hTN
    ((symDefect_le_opDefect (hj := hi) T).trans_lt hd)

/-- Both attained 0/2 normal endpoint dichotomies. The zero representation
is included. The only analytic input retained is the finite trace premise. -/
theorem normal_dichotomies_of_finite_traces (hTrace : FiniteCornersHaveNormalTrace P) :
    HasDichotomy i (opDefect i hi) (IsUltraweaklyContinuous P N) ∧
      HasDichotomy i (symDefect i) (IsUltraweaklyContinuous P N) := by
  have h := normal_upperWitness P N i hi
  exact ⟨assemble_opDefect_dichotomy _ (exists_normal_expectation_of_opDefect_lt_two P N hPN hTrace)
    h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2,
    assemble_symDefect_dichotomy (hj := hi) _ (exists_normal_expectation_of_symDefect_lt_two P N hPN hTrace)
    h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2⟩
end ExpectationGap.MixedCornerExpectation
