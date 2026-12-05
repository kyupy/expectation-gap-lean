import NormalCornerTesterCore
import NormalTesterBounds
import LiteralCornerInclusion
import OrdinarySymmetryLift

/-! Both sharp bounds hold for a single actual normal unital tester between
the literal corners, not just for a formal pair of isomorphic algebras. -/
noncomputable section
open scoped Topology CStarAlgebra
namespace ExpectationGap.LiteralCornerTester
open Candidate2AlgebraCorner Candidate2FiniteBranch OrdinaryCornerInclusion ConcreteVectorState
open Statement LiteralCornerInclusion NormalCornerTesterCore
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 550000

private theorem opDefect_congr {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]
    (i j : P →⋆ₐ[ℂ] A) (hi : Function.Injective i) (hj : Function.Injective j) (he : i = j)
    (W : A →L[ℂ] P) : opDefect i hi W = opDefect j hj W := by subst j; rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N)
  (p : P.toStarSubalgebra) (hp : IsStarProjection p)
local notation "i" => originalInclusion P N hPN
local notation "C" => corner P p hp
local notation "X" => corner N (i p) (hp.map i)
local notation "j" => originalInclusion C X (literal_corner_le P N hPN p hp)
local notation "k" => cornerInclusion N P i p hp

/-- The two inequalities are simultaneous. The lifted symmetry need only be a
selfadjoint contraction, as ensured by the actual unit-fill construction. -/
theorem exists_literal_corner_tester_with_both_defects
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T) :
    ∃ W : (X).toStarSubalgebra →L[ℂ] (C).toStarSubalgebra, boundedUnital W ∧ NormalMap X C W ∧
      opDefect j (StarSubalgebra.inclusion_injective _) W ≤ opDefect i (StarSubalgebra.inclusion_injective _) T ∧
      symDefect j W ≤ symDefect i T := by
  have hi : Function.Injective i := StarSubalgebra.inclusion_injective _
  have hk := cornerInclusion_injective N P i p hp hi
  have hj : Function.Injective j := StarSubalgebra.inclusion_injective _
  have h := exists_normal_compared_tester N P i p hp hi T hT hTN
  let W := h.choose
  have hw := h.choose_spec
  have hB (a : (C).toStarSubalgebra) : ∃ b : P.toStarSubalgebra,
      ‖W (k a) - a‖ ≤ ‖T (i b) - b‖ ∧ ‖b‖ ≤ ‖a‖ ∧ (IsSelfAdjoint a → IsSelfAdjoint b) := by
    let b := (hw.2.2 a).choose
    have hb := (hw.2.2 a).choose_spec
    exact ⟨b, (congrArg norm hb.1).le.trans (compression_norm P p hp _), hb.2⟩
  have hB' := NormalTesterBounds.both_le i hi k hk T W hB
    (fun b => OrdinarySymmetryLift.selfAdjoint_test_le_symDefect P i hi T hT (x := b))
  have he : k = j := cornerInclusion_eq_literal P N hPN p hp
  exact ⟨W, hw.1, hw.2.1,
    (opDefect_congr k j hk hj he W).symm.le.trans hB'.1,
    (congrArg (fun f => symDefect f W) he).symm.le.trans hB'.2⟩

theorem exists_literal_corner_tester_of_opDefect
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T) :
    ∃ W : (X).toStarSubalgebra →L[ℂ] (C).toStarSubalgebra, boundedUnital W ∧ NormalMap X C W ∧
      opDefect j (StarSubalgebra.inclusion_injective _) W ≤ opDefect i (StarSubalgebra.inclusion_injective _) T := by
  have h := exists_literal_corner_tester_with_both_defects P N hPN p hp T hT hTN
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩

theorem exists_literal_corner_tester_of_symDefect
    (T : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (hTN : NormalMap N P T) :
    ∃ W : (X).toStarSubalgebra →L[ℂ] (C).toStarSubalgebra, boundedUnital W ∧ NormalMap X C W ∧
      symDefect j W ≤ symDefect i T := by
  have h := exists_literal_corner_tester_with_both_defects P N hPN p hp T hT hTN
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2⟩
end ExpectationGap.LiteralCornerTester
