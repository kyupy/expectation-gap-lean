import OrdinaryUnitalCornerTester

/-! Defect comparison for an actual normal tester and any represented cut. -/
noncomputable section
open scoped Topology CStarAlgebra
namespace ExpectationGap.NormalCornerTesterCore
open Candidate2AlgebraCorner Candidate2FiniteBranch OrdinaryCornerInclusion
open OrdinaryLiftedDefect OrdinaryUnitalCornerTester ConcreteVectorState Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 700000

private theorem comp_unit {X Y Z : Type*} [CStarAlgebra X] [CStarAlgebra Y] [CStarAlgebra Z]
    (T : X →L[ℂ] Y) (C : Y →L[ℂ] Z) (ht : T 1 = 1) (hc : C 1 = 1) : (C.comp T) 1 = 1 :=
  (congrArg C ht).trans hc

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (M : VonNeumannAlgebra H) (R : VonNeumannAlgebra K)
    (i : R.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
    (p : R.toStarSubalgebra) (hp : IsStarProjection p)
local notation "C" => corner R p hp
local notation "X" => corner M (i p) (hp.map i)
local notation "j" => cornerInclusion M R i p hp

theorem compression_norm (b : R.toStarSubalgebra) : ‖boundedCompression R p hp b‖ ≤ ‖b‖ :=
  (norm_embedding R p hp (compression R p hp b)).symm.le.trans
    ((congrArg norm (embedding_compression R p hp b)).le.trans ((norm_mul_le _ _).trans
     ((mul_le_of_le_one_right (norm_nonneg _) hp.norm_le).trans ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le)))))

theorem compression_unit : boundedCompression R p hp 1 = 1 :=
  embedding_injective R p hp <| (embedding_compression R p hp 1).trans
    ((congrArg (· * p) (mul_one p)).trans (hp.isIdempotentElem.eq.trans (embedding_unit R p hp).symm))

private theorem compressed_error {B Z : Type*} [CStarAlgebra B] [CStarAlgebra Z]
    (L : B →L[ℂ] Z) (x y : B) (a b : Z) (hx : a = L x) (hy : L y = b) :
    a - b = L (x-y) := (congrArg₂ (· - ·) hx hy.symm).trans (map_sub L x y).symm

/-- The same unital normal corner tester controls the norm of every ambient
error, and preserves selfadjointness of the corresponding lifted test. -/
theorem exists_normal_compared_tester (hi : Function.Injective i)
    (T : M.toStarSubalgebra →L[ℂ] R.toStarSubalgebra) (hT : T 1 = 1) (hTN : NormalMap M R T) :
    ∃ W : (X).toStarSubalgebra →L[ℂ] (C).toStarSubalgebra, W 1 = 1 ∧ NormalMap X C W ∧
      ∀ a : (C).toStarSubalgebra, ∃ b : R.toStarSubalgebra,
        W (j a) - a = boundedCompression R p hp (T (i b) - b) ∧
        ‖b‖ ≤ ‖a‖ ∧ (IsSelfAdjoint a → IsSelfAdjoint b) := by
  let L := boundedCompression R p hp
  have hL : NormalMap R C L := normal_compression R p hp
  let V := L.comp T
  have hV : NormalMap M C V := hL.comp hTN
  have hv1 := comp_unit T L hT (compression_unit R p hp)
  have h := exists_normal_unital_corner_tester M R i hi p hp V hV hv1
  let W := h.choose
  have hw := h.choose_spec
  refine ⟨W, hw.2.1, hw.1, fun a => ?_⟩
  let b := (hw.2.2 a).choose
  have hb := (hw.2.2 a).choose_spec
  exact ⟨b, compressed_error L (T (i b)) b (W (j a)) a hb.2.1 hb.1, hb.2.2⟩

end ExpectationGap.NormalCornerTesterCore
