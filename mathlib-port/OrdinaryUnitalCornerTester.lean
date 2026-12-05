import OrdinaryCornerInclusion
import OrdinarySymmetryLift
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# A unital tester on the actual corner, without a larger defect

The zero-extension embedding of a corner sends its unit to the cutting projection.
On a nonzero corner, fill the complementary block with one normal vector state.
On the smaller algebra this is an orthogonal sum, hence the norm is the maximum
of the block norms. For symmetry tests the scalar is real, so the resulting
element in the full represented smaller algebra is a selfadjoint contraction.
The zero corner is treated separately and does not require a state.
-/

noncomputable section
open scoped Topology CStarAlgebra StarRing InnerProductSpace ComplexOrder

namespace ExpectationGap.OrdinaryUnitalCornerTester

open ConcreteVectorState UltraweakOperations OrdinaryScalarExtension OrdinaryLiftedDefect
open OrdinaryCornerInclusion Candidate2AlgebraCorner Candidate2FiniteBranch Candidate2CornerFixed
open ExpectationGap.Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- The scalar-valued normal functional multiplied by a fixed target element is normal. -/
theorem normal_smulRight (X : VonNeumannAlgebra H) (Y : VonNeumannAlgebra J)
    (φ : X.toStarSubalgebra →L[ℂ] ℂ) (hn : NormalScalar X φ) (b : Y.toStarSubalgebra) :
    NormalMap X Y (φ.smulRight b) := by
  let _ : TopologicalSpace (WOTCarrier X) := ultraweakTopology X
  apply (continuous_ultraweak_rng_iff Y).mpr
  intro u v
  change Continuous (fun x : WOTCarrier X =>
    ultraweakCoeff Y u v (smulWOT Y (φ (wotToNorm X x)) (normToWOT Y b)))
  simp_rw [ultraweakCoeff_smul]
  exact (show Continuous (fun x : WOTCarrier X => φ (wotToNorm X x)) from hn).mul_const _

/-- Extension of the corner with a scalar complementary block. -/
def fill (R : VonNeumannAlgebra H) (e : R.toStarSubalgebra) (he : IsStarProjection e)
    (x : (corner R e he).toStarSubalgebra) (z : ℂ) : R.toStarSubalgebra :=
  embedding R e he x + z • (1 - e)

theorem fill_norm_le (R : VonNeumannAlgebra H) (e : R.toStarSubalgebra) (he : IsStarProjection e)
    (x : (corner R e he).toStarSubalgebra) {z : ℂ} (hz : ‖z‖ ≤ ‖x‖) :
    ‖fill R e he x z‖ ≤ ‖x‖ := by
  let E := embedding R e he
  have hl : e * E x = E x := by
    calc
      _ = E 1 * E x := congrArg (fun y => y * E x) (embedding_unit R e he).symm
      _ = _ := by rw [← map_mul, one_mul]
  have hr : E x * e = E x := by
    calc
      _ = E x * E 1 := congrArg (fun y => E x * y) (embedding_unit R e he).symm
      _ = _ := by rw [← map_mul, mul_one]
  have horth : E x ⋆⟂ (1 - e) := by
    constructor
    · rw [he.one_sub.isSelfAdjoint.star_eq, mul_sub, mul_one, hr, sub_self]
    · rw [he.one_sub.isSelfAdjoint.star_eq, sub_mul, one_mul, hl, sub_self]
  change ‖E x + z • (1 - e)‖ ≤ ‖x‖
  rw [(horth.smul_right z).norm_add, max_le_iff]
  exact ⟨(norm_embedding R e he x).le, (norm_smul_le z _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) he.one_sub.norm_le).trans hz)⟩

theorem compression_fill (R : VonNeumannAlgebra H) (e : R.toStarSubalgebra)
    (he : IsStarProjection e) (x : (corner R e he).toStarSubalgebra) (z : ℂ) :
    compression R e he (fill R e he x z) = x := by
  apply embedding_injective R e he
  have hs := (mem_range_embedding_iff R e he (embedding R e he x)).mp ⟨x, rfl⟩
  rw [embedding_compression, fill, mul_add, Algebra.mul_smul_comm, he.mul_one_sub_self,
    smul_zero, add_zero, hs]

theorem fill_selfAdjoint (R : VonNeumannAlgebra H) (e : R.toStarSubalgebra)
    (he : IsStarProjection e) {x : (corner R e he).toStarSubalgebra} (hx : IsSelfAdjoint x)
    {z : ℂ} (hz : IsSelfAdjoint z) : IsSelfAdjoint (fill R e he x z) := by
  change star (embedding R e he x + z • (1 - e)) = _
  rw [star_add, star_smul, (hx.map (embedding R e he)).star_eq, hz.star_eq,
    he.one_sub.isSelfAdjoint.star_eq]
  rfl

private theorem fill_agrees (M : VonNeumannAlgebra H) (R : VonNeumannAlgebra J)
    (i : R.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (e : R.toStarSubalgebra)
    (he : IsStarProjection e) (a : (corner R e he).toStarSubalgebra) (z : ℂ) :
    embedding M (i e) (he.map i) (cornerInclusion M R i e he a) + z • (1 - i e) =
      i (fill R e he a z) := by
  calc
    _ = i (embedding R e he a) + z • (1 - i e) :=
      congrArg (fun y => y + z • (1 - i e)) (embedding_cornerInclusion M R i e he a)
    _ = i (embedding R e he a) + i (z • (1-e)) := by
      rw [map_smul i, map_sub i, map_one i]
    _ = _ := (map_add i _ _).symm

private theorem carrierSubsingleton (X : VonNeumannAlgebra H) (h : Subsingleton H) :
    Subsingleton X.toStarSubalgebra := by
  constructor
  intro a b
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact h.elim _ _

/-- A normal contractive Hermitian scalar functional, unital unless the
whole source algebra is trivial. This also handles the zero Hilbert space. -/
private theorem normalScalarOrZero (X : VonNeumannAlgebra H) :
    ∃ φ : X.toStarSubalgebra →L[ℂ] ℂ, NormalScalar X φ ∧ ‖φ‖ ≤ 1 ∧
      (∀ a : X.toStarSubalgebra, IsSelfAdjoint a → IsSelfAdjoint (φ a)) ∧
      (φ 1 = 1 ∨ Subsingleton X.toStarSubalgebra) := by
  refine (subsingleton_or_nontrivial H).elim (fun hzero => ?_) (fun hn => ?_)
  · refine ⟨0, ?_, by simp, fun _ _ => IsSelfAdjoint.zero _, Or.inr (carrierSubsingleton X hzero)⟩
    change Continuous[ultraweakTopology X, inferInstance] (fun _ : WOTCarrier X => (0 : ℂ))
    exact @continuous_const _ _ (ultraweakTopology X) inferInstance _
  · let _ : Nontrivial H := hn
    let ξ₀ := Classical.choose (exists_ne (0 : H))
    have hξ₀ : ξ₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : H))
    let ξ := (‖ξ₀‖⁻¹ : ℂ) • ξ₀
    have hξ : ‖ξ‖ = 1 := norm_smul_inv_norm hξ₀
    exact ⟨vectorFunctional X ξ, continuous_vectorFunctional_ultraweak X ξ,
      (norm_vectorFunctional X hξ).le, fun _ ha => ha.map (positiveVectorFunctional X ξ),
      Or.inl (vectorFunctional_one X hξ)⟩

set_option maxHeartbeats 450000 in
/-- A unital normal corner tester. Each of its range tests is a test on an
actual element in the represented smaller algebra, without increasing the norm.
Selfadjoint tests stay selfadjoint. No centrality in the ambient algebra is used. -/
theorem exists_normal_unital_corner_tester (M : VonNeumannAlgebra H) (R : VonNeumannAlgebra J)
    (i : R.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hi : Function.Injective i)
    (e : R.toStarSubalgebra) (he : IsStarProjection e)
    (V : M.toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra)
    (hVN : NormalMap M (corner R e he) V) (hV1 : V 1 = 1) :
    ∃ W : (corner M (i e) (he.map i)).toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra,
      NormalMap (corner M (i e) (he.map i)) (corner R e he) W ∧ W 1 = 1 ∧
      ∀ a : (corner R e he).toStarSubalgebra, ∃ b : R.toStarSubalgebra,
        compression R e he b = a ∧ W (cornerInclusion M R i e he a) = V (i b) ∧
        ‖b‖ ≤ ‖a‖ ∧ (IsSelfAdjoint a → IsSelfAdjoint b) := by
  let q := i e
  let hq := he.map i
  let X := corner M q hq
  let jC := cornerInclusion M R i e he
  let φ := Classical.choose (normalScalarOrZero X)
  have hφ := Classical.choose_spec (normalScalarOrZero X)
  let L := boundedEmbedding M q hq + φ.smulRight (1-q)
  have hLn : NormalMap X M L := by
    let _ : TopologicalSpace (WOTCarrier X) := ultraweakTopology X
    exact continuous_ultraweak_add_of M (continuous_corner_embedding M q hq)
      (normal_smulRight X M φ hφ.1 (1-q))
  let W := V.comp L
  refine ⟨W, hVN.comp hLn, ?_, ?_⟩
  · refine hφ.2.2.2.elim (fun hφ1 => ?_) (fun hZX => ?_)
    · have hL1 : L 1 = 1 := by
        change embedding M q hq 1 + φ 1 • (1-q) = 1
        rw [embedding_unit, hφ1, one_smul, add_comm, sub_add_cancel]
      exact (congrArg V hL1).trans hV1
    · exact cornerInclusion_injective M R i e he hi (hZX.elim (jC (W 1)) (jC 1))
  · intro a
    let z := φ (jC a)
    refine ⟨fill R e he a z, compression_fill R e he a z, ?_, ?_, ?_⟩
    · exact congrArg V (fill_agrees M R i e he a z)
    · apply fill_norm_le
      exact (φ.le_opNorm _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hφ.2.1).trans
        (NonUnitalStarAlgHom.norm_apply_le jC a)
    · intro ha
      exact fill_selfAdjoint R e he ha (hφ.2.2.1 _ (ha.map jC))

end ExpectationGap.OrdinaryUnitalCornerTester
