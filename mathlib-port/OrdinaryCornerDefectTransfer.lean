import OrdinaryUnitalCornerTester
import ExpectationGapAssembly

/-!
# Sharp normal unital corner testers for both ordinary defects

The op-norm branch tests the complex ball. The symmetry branch tests only
selfadjoint elements in the represented envelope; it does not use any bound on
the complex-ball defect of the ordinary tester.
-/
noncomputable section
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinaryCornerDefectTransfer

open ConcreteVectorState OrdinaryLiftedDefect OrdinaryCornerInclusion OrdinarySymmetryLift
open OrdinaryUnitalCornerTester OrdinaryScalarExtension Candidate2AlgebraCorner Candidate2FiniteBranch
open ExpectationGap.Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- The two distinct sizes on a bounded tester. -/
inductive Test
  | op
  | sym

def Test.defect {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]
    (t : Test) (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j) (T : A →L[ℂ] P) : ℝ :=
  match t with
  | .op => opDefect j hj T
  | .sym => symDefect j T

variable {A H K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem norm_le_one_of_symmetry {B : Type*} [CStarAlgebra B] {a : B}
    (h : star a = a) (h2 : a * a = 1) : ‖a‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim a 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary (show a ∈ unitary B from
      ⟨by rwa [h], by rwa [h]⟩)).le

set_option maxHeartbeats 1800000 in
theorem exists_normal_corner_tester_with_defect_le (t : Test)
    (M R : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (πA : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπA : Function.Injective πA)
    (hDM : WOTBallDense M πA) (hSM : RealizesStates M πA)
    (i : R.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hi : Function.Injective i)
    (hin : NormalMap R M i) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (πP : P.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra)
    (hag : ∀ x, i (πP x) = πA (j x)) (hDR : WOTBallDense R πP)
    (ρ : R.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra) (hr : ∀ x, ρ (πP x) = x)
    (e : R.toStarSubalgebra) (he : IsStarProjection e) (hρe : ρ e = 1)
    (k : (corner R e he).toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
    (hk : ∀ x, k x = ρ (embedding R e he x))
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) :
    ∃ W : (corner M (i e) (he.map i)).toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra,
      NormalMap (corner M (i e) (he.map i)) (corner R e he) W ∧ W 1 = 1 ∧
      t.defect (cornerInclusion M R i e he) (cornerInclusion_injective M R i e he hi) W ≤
        t.defect j hj T := by
  let jC := cornerInclusion M R i e he
  cases t with
  | op =>
    let D := T.comp (boundedInclusion j hj) - ContinuousLinearMap.id ℂ P.toStarSubalgebra
    have hbound (a : P.toStarSubalgebra) (ha : ‖a‖ ≤ 1) : ‖T (j a) - a‖ ≤ ‖D‖ :=
      (D.le_opNorm a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
    have hL := exists_normal_lift_with_norm_defect M R P πA hπA hDM hSM
      i hi hin j πP hag hDR ρ hr e he hρe k hk T hT (norm_nonneg D) hbound
    let V := hL.choose
    have hV := hL.choose_spec
    have hR := exists_normal_unital_corner_tester M R i hi e he V hV.1 hV.2.1
    let W := hR.choose
    have hW := hR.choose_spec
    refine ⟨W, hW.1, hW.2.1, ?_⟩
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg D)
    intro a ha
    let b := (hW.2.2 a).choose
    have hb := (hW.2.2 a).choose_spec
    change ‖W (jC a) - a‖ ≤ ‖D‖
    have heq : W (jC a) - a = V (i b) - compression R e he b :=
      congrArg₂ (· - ·) hb.2.1 hb.1.symm
    rw [heq]
    let G := V.comp (boundedInclusion i hi) - boundedCompression R e he
    exact ((G.le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) (hb.2.2.1.trans ha.le))).trans hV.2.2.2
  | sym =>
    have hL := exists_normal_lift_with_symmetry_floor M R P πA hπA hDM hSM
      i hi hin j hj πP hag hDR ρ hr e he hρe k hk T hT
    let V := hL.choose
    have hV := hL.choose_spec
    have hR := exists_normal_unital_corner_tester M R i hi e he V hV.1 hV.2.1
    let W := hR.choose
    have hW := hR.choose_spec
    refine ⟨W, hW.1, hW.2.1, ?_⟩
    change symDefect jC W ≤ symDefect j T
    apply csSup_le
    · exact ⟨‖W (jC 1) - 1‖, 1, star_one _, mul_one _, rfl⟩
    · rintro r ⟨a, hsa, ha2, rfl⟩
      let b := (hW.2.2 a).choose
      have hb := (hW.2.2 a).choose_spec
      have heq : W (jC a) - a = V (i b) - compression R e he b :=
        congrArg₂ (· - ·) hb.2.1 hb.1.symm
      rw [heq]
      exact hV.2.2.2.1 b (hb.2.2.2 hsa) (hb.2.2.1.trans (norm_le_one_of_symmetry hsa ha2))

end ExpectationGap.OrdinaryCornerDefectTransfer
