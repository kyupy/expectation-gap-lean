import BimoduleCompletePositivity
import UltraweakOperations

/-!
# Tracial GNS compression

Assuming an isometry intertwines the left actions and their right
commutant actions, compression by it gives a normal positive unital
bimodule retraction. We do not construct the isometry or identify
the tracial GNS commutant in this module.
-/

noncomputable section
open scoped Topology

namespace Candidate2TracialCompression

open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra

/-- Operator compression by a fixed map is bounded and complex-linear. -/
def compress (V : H →L[ℂ] K) : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H K H V.adjoint).comp ((ContinuousLinearMap.compL ℂ H K K).flip V)

@[simp]
theorem compress_apply (V : H →L[ℂ] K) (T : K →L[ℂ] K) :
    compress V T = V.adjoint.comp (T.comp V) := rfl

theorem compress_nonneg (V : H →L[ℂ] K) {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    0 ≤ compress V T :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj V)

theorem compress_one (V : H →ₗᵢ[ℂ] K) : compress V.toContinuousLinearMap 1 = 1 := by
  rw [compress_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  exact V.adjoint_comp_self

theorem norm_compress_le_one (V : H →ₗᵢ[ℂ] K) : ‖compress V.toContinuousLinearMap‖ ≤ 1 := by
  let L := V.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun ξ ↦ by simp [L]
  have hadj : ‖L.adjoint‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hL
  refine (compress L).opNorm_le_bound zero_le_one fun T ↦ ?_
  rw [compress_apply]
  calc
    _ ≤ ‖L.adjoint‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T.comp L‖ := mul_le_of_le_one_left (norm_nonneg _) hadj
    _ ≤ ‖T‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T‖ := by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hL

private theorem adjoint_intertwines (V : H →L[ℂ] K) {b : H →L[ℂ] H} {c : K →L[ℂ] K}
    (h : (star c).comp V = V.comp (star b)) : V.adjoint.comp c = b.comp V.adjoint := by
  have h' := congrArg (fun W : H →L[ℂ] K ↦ W.adjoint) h
  simpa only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint, star_star]
    using h'

theorem compress_mul_left (V : H →L[ℂ] K) {b : H →L[ℂ] H} {c : K →L[ℂ] K}
    (h : (star c).comp V = V.comp (star b)) (T : K →L[ℂ] K) :
    compress V (c * T) = b * compress V T := by
  change V.adjoint.comp ((c.comp T).comp V) = b.comp (V.adjoint.comp (T.comp V))
  calc
    _ = (V.adjoint.comp c).comp (T.comp V) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [adjoint_intertwines V h, ContinuousLinearMap.comp_assoc]

theorem compress_mul_right (V : H →L[ℂ] K) {b : H →L[ℂ] H} {c : K →L[ℂ] K}
    (h : c.comp V = V.comp b) (T : K →L[ℂ] K) :
    compress V (T * c) = compress V T * b := by
  change V.adjoint.comp ((T.comp c).comp V) = (V.adjoint.comp (T.comp V)).comp b
  simp only [ContinuousLinearMap.comp_assoc, h]

/-- If each operator in the target commutant has an intertwining lift in
the source commutant, compression lands in the actual target algebra. -/
theorem compress_mem_of_commutant (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H)
    (V : H →L[ℂ] K)
    (hRight : ∀ b ∈ P.commutant, ∃ c ∈ N.commutant,
      c.comp V = V.comp b ∧ (star c).comp V = V.comp (star b))
    {T : K →L[ℂ] K} (hT : T ∈ N) : compress V T ∈ P := by
  rw [← P.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb
  obtain ⟨c, hc, hcv, hcvStar⟩ := hRight b hb
  have hcomm : T * c = c * T := (VonNeumannAlgebra.mem_commutant_iff.mp hc) T hT
  rw [← compress_mul_left V hcvStar, ← compress_mul_right V hcv, hcomm]

/-- Restrict operator compression to the indicated source and range algebras. -/
def compressInto (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H) (V : H →L[ℂ] K)
    (hmem : ∀ T ∈ N, compress V T ∈ P) : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra :=
  ((compress V).comp ⟨N.toStarSubalgebra.subtype.toLinearMap, continuous_subtype_val⟩).codRestrict
    P.toStarSubalgebra.toSubalgebra.toSubmodule fun T ↦ hmem T.val T.property

@[simp]
theorem compressInto_val (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H) (V : H →L[ℂ] K)
    (hmem : ∀ T ∈ N, compress V T ∈ P) (T : N.toStarSubalgebra) :
    (compressInto N P V hmem T).val = V.adjoint.comp (T.val.comp V) := rfl

theorem compressInto_nonneg (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H) (V : H →L[ℂ] K)
    (hmem : ∀ T ∈ N, compress V T ∈ P) {T : N.toStarSubalgebra} (hT : 0 ≤ T) :
    0 ≤ compressInto N P V hmem T :=
  compress_nonneg V (show 0 ≤ T.val from hT)

theorem compressInto_one (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H) (V : H →ₗᵢ[ℂ] K)
    (hmem : ∀ T ∈ N, compress V.toContinuousLinearMap T ∈ P) :
    compressInto N P V.toContinuousLinearMap hmem 1 = 1 :=
  Subtype.ext (compress_one V)

theorem compressInto_ultraweak (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H) (V : H →L[ℂ] K)
    (hmem : ∀ T ∈ N, compress V T ∈ P) :
    Continuous[ultraweakTopology N, ultraweakTopology P] (fun T : WOTCarrier N ↦
      normToWOT P (compressInto N P V hmem (wotToNorm N T))) :=
  continuous_ultraweak_sandwich N P V.adjoint V hmem

/-- The left intertwiner yields the fixing and both bimodule identities. -/
theorem compressInto_bimodule_retraction (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra H)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (V : H →ₗᵢ[ℂ] K)
    (hmem : ∀ T ∈ N, compress V.toContinuousLinearMap T ∈ P)
    (hLeft : ∀ p : P.toStarSubalgebra,
      (j p).val.comp V.toContinuousLinearMap = V.toContinuousLinearMap.comp p.val) :
    (∀ p, compressInto N P V.toContinuousLinearMap hmem (j p) = p) ∧
    (∀ p T, compressInto N P V.toContinuousLinearMap hmem (j p * T) =
      p * compressInto N P V.toContinuousLinearMap hmem T) ∧
    (∀ p T, compressInto N P V.toContinuousLinearMap hmem (T * j p) =
      compressInto N P V.toContinuousLinearMap hmem T * p) := by
  have hleftStar (p : P.toStarSubalgebra) :
      (star (j p).val).comp V.toContinuousLinearMap = V.toContinuousLinearMap.comp (star p.val) := by
    have h := hLeft (star p)
    rw [map_star] at h
    exact h
  have hhL (p : P.toStarSubalgebra) (T : N.toStarSubalgebra) :
      compressInto N P V.toContinuousLinearMap hmem (j p * T) =
        p * compressInto N P V.toContinuousLinearMap hmem T :=
    Subtype.ext (compress_mul_left V.toContinuousLinearMap (hleftStar p) T.val)
  refine ⟨?_, hhL, fun p T ↦ Subtype.ext
    (compress_mul_right V.toContinuousLinearMap (hLeft p) T.val)⟩
  intro p
  simpa only [mul_one, compressInto_one] using hhL p 1

section Ordered

variable {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra H}
  [StarOrderedRing N.toStarSubalgebra] [StarOrderedRing P.toStarSubalgebra]

/-- Given the tracial intertwining data, the same compression is a
conditional expectation and is continuous for the concrete ultraweak topologies. -/
theorem exists_ultraweak_expectation_of_intertwining
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (V : H →ₗᵢ[ℂ] K)
    (hLeft : ∀ p : P.toStarSubalgebra,
      (j p).val.comp V.toContinuousLinearMap = V.toContinuousLinearMap.comp p.val)
    (hRight : ∀ b ∈ P.commutant, ∃ c ∈ N.commutant,
      c.comp V.toContinuousLinearMap = V.toContinuousLinearMap.comp b ∧
      (star c).comp V.toContinuousLinearMap = V.toContinuousLinearMap.comp (star b)) :
    ∃ E : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j E ∧
        Continuous[ultraweakTopology N, ultraweakTopology P] (fun T : WOTCarrier N ↦
          normToWOT P (E (wotToNorm N T))) := by
  have hmem (T : K →L[ℂ] K) (hT : T ∈ N) : compress V.toContinuousLinearMap T ∈ P :=
    compress_mem_of_commutant N P V.toContinuousLinearMap hRight hT
  let E := compressInto N P V.toContinuousLinearMap hmem
  obtain ⟨hfix, hL, hR⟩ := compressInto_bimodule_retraction N P j V hmem hLeft
  have hpos (T : N.toStarSubalgebra) (hT : 0 ≤ T) :
      0 ≤ E T := compressInto_nonneg N P V.toContinuousLinearMap hmem hT
  exact ⟨E, ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule j E hpos hL hR, hfix, hL, hR⟩,
    compressInto_ultraweak N P V.toContinuousLinearMap hmem⟩

end Ordered

end Candidate2TracialCompression
