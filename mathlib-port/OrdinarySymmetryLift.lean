import OrdinarySelfAdjointDensity
import OrdinaryLiftedDefect
import SpectralEffectDensity

/-!
# Sharp transfer of the symmetry-only defect

The original algebra being tested is a concrete von Neumann algebra.
Its effects are norm limits of convex combinations of projections; this
gives a bound on selfadjoint contractions. The represented selfadjoint
ball, not the complex ball, carries this bound to the envelope.

The lifted map is unital on the full envelope. Using the full unit
before passing to the central corner recovers precisely half of the
original symmetry defect as the effect-floor error. Unitality of the
restriction to the ambient corner is neither needed nor asserted.
-/

noncomputable section
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinarySymmetryLift

open ConcreteVectorState OrdinaryScalarExtension OrdinaryMapExtension OrdinarySelfAdjointDensity
open OrdinaryLiftedDefect Candidate2AlgebraCorner Candidate2FiniteBranch Candidate2Hermitian
open ExpectationGap.Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {A H K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 700000 in
/-- Original symmetries control the original selfadjoint unit ball exactly.
The input into spectral approximation is the effect `(1+x)/2`. -/
theorem selfAdjoint_test_le_symDefect (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) {x : P.toStarSubalgebra}
    (hx : IsSelfAdjoint x) (hx1 : ‖x‖ ≤ 1) :
    ‖T (j x) - x‖ ≤ symDefect j T := by
  let b : P.toStarSubalgebra := (2 : ℝ)⁻¹ • (x + 1)
  have hlo : -(1 : P.toStarSubalgebra) ≤ x :=
    (neg_le_neg (by simpa only [map_one] using algebraMap_mono P.toStarSubalgebra hx1)).trans
      (hx.neg_algebraMap_norm_le_self _)
  have hhi : x ≤ (1 : P.toStarSubalgebra) :=
    (hx.le_algebraMap_norm_self _).trans (by simpa only [map_one] using algebraMap_mono P.toStarSubalgebra hx1)
  have hb0 : 0 ≤ b := smul_nonneg (by norm_num) (neg_le_iff_add_nonneg.mp hlo)
  have hbone : ((2 : ℝ)⁻¹) • ((1 : P.toStarSubalgebra) + 1) = 1 := by
    rw [← two_smul ℝ, ← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hb1 : b ≤ 1 := (smul_le_smul_of_nonneg_left (add_le_add hhi (le_refl 1))
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹)).trans_eq hbone
  have hb := closedConvexHull_projection_test_le_half_symDefect j hj T hT
    (Candidate2Spectral.effect_mem_closedConvexHull_projections P b hb0 hb1)
  have hxrep : x = b + b - 1 := by dsimp only [b]; module
  have hdiff : T (j x) - x = (T (j b) - b) + (T (j b) - b) := by
    conv_lhs => rw [hxrep]
    simp only [map_sub, map_add, map_one, hT]
    abel
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

/-- Center a full effect at the unit of its original domain.  No
positivity of the tester and no complex operator-norm bound are used. -/
theorem half_bound_on_effect {B C : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [CStarAlgebra C] (D : B →L[ℂ] C) (hD1 : D 1 = 0)
    {d : ℝ} (hD : ∀ x : B, IsSelfAdjoint x → ‖x‖ ≤ 1 → ‖D x‖ ≤ d)
    (a : B) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ‖D a‖ ≤ d / 2 := by
  have hsa := IsSelfAdjoint.of_nonneg ha0
  have hu : IsSelfAdjoint (a + a - 1) := (hsa.add hsa).sub (IsSelfAdjoint.one _)
  have hh := hD _ hu (Candidate2Effects.centered_effect_norm a ha0 ha1)
  have heq : D (a + a - 1) = (2 : ℂ) • D a := by
    simp only [map_sub, map_add, hD1, sub_zero, two_smul]
  rw [heq, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hh
  linarith

set_option maxHeartbeats 1400000 in
/-- The actual lift of an ordinary tester has the original symmetry-error
bound on all represented-envelope selfadjoint contractions. Its Hermitian
part then satisfies the sharp effect floor on the concrete central corner. -/
theorem exists_normal_lift_with_symmetry_floor [PartialOrder A] [StarOrderedRing A]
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
    ∃ V : M.toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra,
      NormalMap M (corner R e he) V ∧ V 1 = 1 ∧ (∀ a, V (πA a) = k.symm (T a)) ∧
      (∀ x : R.toStarSubalgebra, IsSelfAdjoint x → ‖x‖ ≤ 1 →
        ‖V (i x) - compression R e he x‖ ≤ symDefect j T) ∧
      (∀ a : (corner R e he).toStarSubalgebra, 0 ≤ a → a ≤ 1 →
        a - algebraMap ℝ (corner R e he).toStarSubalgebra (symDefect j T / 2) ≤
          hermitianPart V (i (embedding R e he a))) := by
  let C := corner R e he
  let ks : P.toStarSubalgebra →L[ℂ] C.toStarSubalgebra :=
    boundedInclusion k.symm.toStarAlgHom k.symm.injective
  obtain ⟨V, hV, _, hnV⟩ := exists_normal_map_extension M C πA hπA hDM hSM (ks.comp T)
  have hA (a : A) : V (πA a) = k.symm (T a) := hV a
  have hV1 : V 1 = 1 := by simpa only [map_one, hT] using hA 1
  have hcomp (x : R.toStarSubalgebra) : k (compression R e he x) = ρ x := by
    rw [hk, embedding_compression, map_mul, map_mul, hρe, one_mul, mul_one]
  have hKr (x : R.toStarSubalgebra) : compression R e he x = k.symm (ρ x) :=
    k.injective (by
      change k (compression R e he x) = k (k.symm (ρ x))
      rw [hcomp, StarAlgEquiv.apply_symm_apply])
  have hnVi : NormalMap R C (fun x => V (i x)) := NormalMap.comp hnV hin
  have hSA (x : R.toStarSubalgebra) (hx : IsSelfAdjoint x) (hx1 : ‖x‖ ≤ 1) :
      ‖V (i x) - compression R e he x‖ ≤ symDefect j T := by
    apply norm_sub_le_of_represented_selfAdjoint R C πP hDR (fun a => V (i a))
      (compression R e he) hnVi (normal_compression R e he) _ hx hx1
    intro a hsa ha1
    rw [hag, hA, hKr, hr, ← map_sub, StarAlgEquiv.norm_map]
    exact selfAdjoint_test_le_symDefect P j hj T hT hsa ha1
  refine ⟨V, hnV, hV1, hA, hSA, ?_⟩
  intro a ha0 ha1
  let E := embedding R e he
  have hE0 : 0 ≤ E a := by simpa only [map_zero] using OrderHomClass.mono E ha0
  have hE1 : E a ≤ 1 := ((OrderHomClass.mono E ha1).trans_eq (embedding_unit R e he)).trans
    (sub_nonneg.mp he.one_sub_nonneg)
  let D := V.comp (boundedInclusion i hi) - boundedCompression R e he
  have hD1 : D 1 = 0 := by
    change V (i 1) - compression R e he 1 = 0
    rw [map_one, hV1, hKr, map_one, map_one, sub_self]
  have hhalf := half_bound_on_effect D hD1 hSA (E a) hE0 hE1
  change ‖V (i (E a)) - compression R e he (E a)‖ ≤ _ at hhalf
  rw [compression_embedding] at hhalf
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha0
  have harg : IsSelfAdjoint (i (E a)) := (hsa.map E).map i
  have hs := hsa.sub (hermitianPart_selfAdjoint V harg)
  apply sub_le_comm.mp
  apply (hs.le_algebraMap_norm_self _).trans
  apply algebraMap_mono
  rw [norm_sub_rev]
  exact (selfAdjoint_test_le V harg hsa).trans hhalf

end ExpectationGap.OrdinarySymmetryLift
