import OrdinaryDefectTransport
import OrdinaryMapExtension
import OrdinaryCentralCorner
import FiniteBranchAssembly

/-!
# Actual lifted tester and defect on the represented subalgebra

On the full represented von Neumann subalgebra, the comparison map is
compression to the central corner, not the unrestricted quotient inverse.
-/

noncomputable section
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinaryLiftedDefect
open Candidate2AlgebraCorner Candidate2FiniteBranch
open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations
open ExpectationGap.OrdinaryScalarExtension ExpectationGap.OrdinaryMapExtension
open ExpectationGap.OrdinaryDefectTransport
attribute [local instance] cstarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 800000 in
/-- Norm-level compression is the actual corner compression. -/
def boundedCompression (R : VonNeumannAlgebra H) (e : R.toStarSubalgebra)
    (he : IsStarProjection e) :
    R.toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra :=
  ({ toFun := compression R e he
     map_add' := fun x y => by
       apply embedding_injective R e he
       simp only [embedding_compression, map_add, mul_add, add_mul]
     map_smul' := fun z x => by
       apply embedding_injective R e he
       simp only [RingHom.id_apply, map_smul, embedding_compression, Algebra.mul_smul_comm,
         Algebra.smul_mul_assoc] } : R.toStarSubalgebra →ₗ[ℂ] (corner R e he).toStarSubalgebra).mkContinuous 1
    fun x => by
      change ‖compression R e he x‖ ≤ 1 * ‖x‖
      rw [← norm_embedding R e he, embedding_compression, one_mul]
      have hne := he.norm_le
      calc
        ‖e * x * e‖ ≤ ‖e * x‖ * ‖e‖ := norm_mul_le _ _
        _ ≤ ‖e * x‖ * 1 := mul_le_mul_of_nonneg_left hne (norm_nonneg _)
        _ = ‖e * x‖ := mul_one _
        _ ≤ ‖e‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hne (norm_nonneg _)
        _ = ‖x‖ := one_mul _

@[simp] theorem boundedCompression_apply (R : VonNeumannAlgebra H) (e : R.toStarSubalgebra)
    (he : IsStarProjection e) (x : R.toStarSubalgebra) :
    boundedCompression R e he x = compression R e he x := rfl

set_option maxHeartbeats 1000000 in
theorem exists_normal_lift_with_norm_defect
    (M R : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (πA : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπA : Function.Injective πA)
    (hDM : WOTBallDense M πA) (hSM : RealizesStates M πA)
    (i : R.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hi : Function.Injective i)
    (hin : NormalMap R M i)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] A)
    (πP : P.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra)
    (hag : ∀ x, i (πP x) = πA (j x)) (hDR : WOTBallDense R πP)
    (ρ : R.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra) (hr : ∀ x, ρ (πP x) = x)
    (e : R.toStarSubalgebra) (he : IsStarProjection e) (hρe : ρ e = 1)
    (k : (corner R e he).toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
    (hk : ∀ x, k x = ρ (embedding R e he x))
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1)
    {d : ℝ} (hd : 0 ≤ d) (hdef : ∀ x : P.toStarSubalgebra, ‖x‖ ≤ 1 → ‖T (j x) - x‖ ≤ d) :
    ∃ V : M.toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra,
      NormalMap M (corner R e he) V ∧ V 1 = 1 ∧ (∀ a, V (πA a) = k.symm (T a)) ∧
      ‖V.comp (ExpectationGap.Statement.boundedInclusion i hi) -
        boundedCompression R e he‖ ≤ d := by
  let C := corner R e he
  let ks : P.toStarSubalgebra →L[ℂ] C.toStarSubalgebra :=
    (k.symm.toAlgEquiv.toLinearEquiv.toLinearMap : P.toStarSubalgebra →ₗ[ℂ] C.toStarSubalgebra).mkContinuous 1
      (fun x => by rw [one_mul]; exact le_of_eq (StarAlgEquiv.norm_map k.symm x))
  obtain ⟨V, hV, _, hnV⟩ := exists_normal_map_extension M C πA hπA hDM hSM (ks.comp T)
  have hA (a : A) : V (πA a) = k.symm (T a) := hV a
  have hV1 : V 1 = 1 := by simpa only [map_one, hT] using hA 1
  let F := V.comp (ExpectationGap.Statement.boundedInclusion i hi) - boundedCompression R e he
  have hFapp (x : R.toStarSubalgebra) : F x = V (i x) - compression R e he x := rfl
  have hnVi : NormalMap R C (fun x => V (i x)) := NormalMap.comp hnV hin
  have hnE := normal_compression R e he
  have hnF : NormalMap R C F := by
    unfold NormalMap at *
    let _ : TopologicalSpace (WOTCarrier R) := ultraweakTopology R
    have hnneg : Continuous[inferInstance, ultraweakTopology C]
        (fun u : WOTCarrier R => smulWOT C (-1) (normToWOT C (compression R e he (wotToNorm R u)))) :=
      @Continuous.comp _ _ _ (ultraweakTopology R) (ultraweakTopology C) (ultraweakTopology C)
        _ _ (continuous_ultraweak_smul C (-1)) hnE
    convert continuous_ultraweak_add_of C hnVi hnneg using 1
    funext u
    have hid (x : C.toStarSubalgebra) : wotToNorm C (normToWOT C x) = x := Subtype.ext rfl
    simp only [hFapp, addWOT, smulWOT, hid, neg_one_smul, sub_eq_add_neg]
  have hcomp (x : R.toStarSubalgebra) : k (compression R e he x) = ρ x := by
    rw [hk, embedding_compression, map_mul, map_mul, hρe, one_mul, mul_one]
  have hKr (x : R.toStarSubalgebra) : compression R e he x = k.symm (ρ x) :=
    k.injective (by
      change k (compression R e he x) = k (k.symm (ρ x))
      rw [hcomp, StarAlgEquiv.apply_symm_apply])
  refine ⟨V, hnV, hV1, hA, opNorm_le_of_represented_bound R C πP hDR F hnF hd ?_⟩
  intro x hx
  rw [hFapp, hag, hA, hKr, hr, ← map_sub, StarAlgEquiv.norm_map]
  exact hdef x hx

end ExpectationGap.OrdinaryLiftedDefect
