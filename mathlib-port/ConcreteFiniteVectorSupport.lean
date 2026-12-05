import ConcreteVectorState
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Finite vector supports in a concrete von Neumann algebra

The support of a finite vector family is the projection onto the closed span
of its commutant orbit. These projections increase to the unit over finite
subsets of the represented Hilbert space. The finite sum of the associated
vector states is faithful on the positive elements supported by each such
projection. No countability or sigma-finiteness of the ambient space is assumed.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder Topology

namespace ExpectationGap.ConcreteFiniteVectorSupport

open ConcreteVectorState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orbit of a finite vector family under the concrete commutant. -/
def generators (M : VonNeumannAlgebra H) (F : Finset H) : Set H :=
  {z | ∃ b ∈ M.commutant, ∃ ξ ∈ F, b ξ = z}

/-- The closed linear span of the commutant orbit. -/
def supportSpace (M : VonNeumannAlgebra H) (F : Finset H) : Submodule ℂ H :=
  (Submodule.span ℂ (generators M F)).topologicalClosure

theorem supportSpace_closed (M : VonNeumannAlgebra H) (F : Finset H) :
    IsClosed (supportSpace M F : Set H) :=
  Submodule.isClosed_topologicalClosure _

private theorem subset_supportSpace (M : VonNeumannAlgebra H) (F : Finset H) :
    generators M F ⊆ supportSpace M F :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

private theorem supportSpace_le {M : VonNeumannAlgebra H} {F : Finset H} {U : Submodule ℂ H}
    (h : generators M F ⊆ U) (hU : IsClosed (U : Set H)) : supportSpace M F ≤ U :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h) hU

private theorem supportSpace_monotone (M : VonNeumannAlgebra H) :
    Monotone (supportSpace M) := by
  intro F G hFG
  refine supportSpace_le ?_ (supportSpace_closed M G)
  rintro z ⟨b, hb, ξ, hξ, rfl⟩
  exact subset_supportSpace M G ⟨b, hb, ξ, hFG hξ, rfl⟩

private theorem supportSpace_invariant (M : VonNeumannAlgebra H) (F : Finset H)
    {b : H →L[ℂ] H} (hb : b ∈ M.commutant) :
    ∀ z ∈ supportSpace M F, b z ∈ supportSpace M F := by
  let U := (supportSpace M F).comap b.toLinearMap
  have hU : IsClosed (U : Set H) := (supportSpace_closed M F).preimage b.continuous
  have hle : supportSpace M F ≤ U := by
    refine supportSpace_le ?_ hU
    rintro z ⟨c, hc, ξ, hξ, rfl⟩
    exact subset_supportSpace M F ⟨b * c, mul_mem hb hc, ξ, hξ, rfl⟩
  exact fun z hz => hle hz

private def projection (M : VonNeumannAlgebra H) (F : Finset H) : H →L[ℂ] H :=
  letI : CompleteSpace (supportSpace M F) := (supportSpace_closed M F).completeSpace_coe
  (supportSpace M F).starProjection

private theorem projection_star (M : VonNeumannAlgebra H) (F : Finset H) :
    IsStarProjection (projection M F) := by
  let : CompleteSpace (supportSpace M F) := (supportSpace_closed M F).completeSpace_coe
  exact isStarProjection_starProjection

private theorem projection_range (M : VonNeumannAlgebra H) (F : Finset H) :
    (projection M F).range = supportSpace M F := by
  let : CompleteSpace (supportSpace M F) := (supportSpace_closed M F).completeSpace_coe
  exact Submodule.range_starProjection _

private theorem projection_mem (M : VonNeumannAlgebra H) (F : Finset H) : projection M F ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (projection_star M F) M).2
  intro b hb
  rw [projection_range]
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 (supportSpace_invariant M F hb)

/-- The support projection of a finite family, represented inside the algebra. -/
def support (M : VonNeumannAlgebra H) (F : Finset H) : M.toStarSubalgebra :=
  ⟨projection M F, projection_mem M F⟩

theorem support_isProjection (M : VonNeumannAlgebra H) (F : Finset H) :
    IsStarProjection (support M F).val :=
  projection_star M F

theorem support_range (M : VonNeumannAlgebra H) (F : Finset H) :
    (support M F).val.range = supportSpace M F :=
  projection_range M F

theorem support_apply_of_mem (M : VonNeumannAlgebra H) {F : Finset H} {ξ : H}
    (hξ : ξ ∈ F) : (support M F).val ξ = ξ := by
  let : CompleteSpace (supportSpace M F) := (supportSpace_closed M F).completeSpace_coe
  change (supportSpace M F).starProjection ξ = ξ
  exact Submodule.starProjection_eq_self_iff.mpr
    (subset_supportSpace M F ⟨1, one_mem M.commutant, ξ, hξ, by simp⟩)

theorem support_nonneg (M : VonNeumannAlgebra H) (F : Finset H) : 0 ≤ support M F :=
  (support_isProjection M F).nonneg

theorem support_le_one (M : VonNeumannAlgebra H) (F : Finset H) : support M F ≤ 1 :=
  sub_nonneg.mp (support_isProjection M F).one_sub.nonneg

theorem support_monotone (M : VonNeumannAlgebra H) : Monotone (support M) := by
  intro F G hFG
  let p := (support M F).val
  let q := (support M G).val
  have hp := support_isProjection M F
  have hq := support_isProjection M G
  have hqp : q * p = p := by
    let : CompleteSpace (supportSpace M F) := (supportSpace_closed M F).completeSpace_coe
    let : CompleteSpace (supportSpace M G) := (supportSpace_closed M G).completeSpace_coe
    change (supportSpace M G).starProjection ∘L (supportSpace M F).starProjection =
      (supportSpace M F).starProjection
    ext ξ
    exact Submodule.starProjection_eq_self_iff.mpr
      (supportSpace_monotone M hFG ((supportSpace M F).starProjection_apply_mem ξ))
  have hpq : p * q = p := by
    have he := congrArg star hqp
    rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at he
    exact he
  have hdiff : IsStarProjection (q - p) := by
    constructor
    · change (q - p) * (q - p) = q - p
      rw [sub_mul, mul_sub, mul_sub, hq.isIdempotentElem.eq, hp.isIdempotentElem.eq,
        hqp, hpq, sub_self, sub_zero]
    · change star (q - p) = q - p
      rw [star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
  exact sub_nonneg.mp hdiff.nonneg

/-- The finite supports exhaust the represented unit in genuine Loewner order,
even for a nonseparable Hilbert space. -/
theorem support_isLUB_one (M : VonNeumannAlgebra H) :
    IsLUB (Set.range (support M)) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact support_le_one M F
  · intro a ha
    change (1 : H →L[ℂ] H) ≤ a.val
    apply ContinuousLinearMap.le_def.mpr
    apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
    intro ξ
    have hξ : (support M {ξ}).val ≤ a.val := ha (Set.mem_range_self ({ξ} : Finset H))
    have hh := (ContinuousLinearMap.isPositive_iff_complex _).mp
      (ContinuousLinearMap.le_def.mp hξ) ξ
    simpa only [sub_apply,
      support_apply_of_mem M (Finset.mem_singleton_self ξ), one_apply_eq_self] using hh

theorem complement_support_antitone (M : VonNeumannAlgebra H) :
    Antitone (fun F => 1 - support M F) :=
  fun _ _ hFG => sub_le_sub_left (support_monotone M hFG) 1

theorem complement_support_isGLB_zero (M : VonNeumannAlgebra H) :
    IsGLB (Set.range fun F => 1 - support M F) 0 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact sub_nonneg.mpr (support_le_one M F)
  · intro a ha
    have h1 : (1 : M.toStarSubalgebra) ≤ 1 - a := (support_isLUB_one M).2 (by
      rintro _ ⟨F, rfl⟩
      exact le_sub_comm.mp (ha (Set.mem_range_self F)))
    simpa only [sub_sub_cancel, sub_self] using sub_le_sub_left h1 (1 : M.toStarSubalgebra)

/-- The real-valued finite sum of vector observations on the represented algebra. -/
def vectorMass (M : VonNeumannAlgebra H) (F : Finset H) (T : M.toStarSubalgebra) : ℝ :=
  ∑ ξ ∈ F, (⟪T.val ξ, ξ⟫_ℂ).re

theorem vectorMass_nonneg (M : VonNeumannAlgebra H) (F : Finset H)
    {T : M.toStarSubalgebra} (hT : 0 ≤ T) : 0 ≤ vectorMass M F T := by
  unfold vectorMass
  exact Finset.sum_nonneg (fun ξ _ =>
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_left ξ)

theorem continuous_vectorMass_wot (M : VonNeumannAlgebra H) (F : Finset H) :
    Continuous (fun T : WOTCarrier M => vectorMass M F (wotToNorm M T)) := by
  unfold vectorMass
  refine continuous_finsetSum _ fun ξ _ => ?_
  change Continuous (fun T : WOTCarrier M => (⟪T.val ξ, ξ⟫_ℂ).re)
  have he : (fun T : WOTCarrier M => (⟪T.val ξ, ξ⟫_ℂ).re) =
      (fun T : WOTCarrier M => (vectorFunctional M ξ (wotToNorm M T)).re) :=
    funext (fun T => inner_re_symm (𝕜 := ℂ) (T.val ξ) ξ)
  rw [he]
  exact Complex.continuous_re.comp (continuous_vectorFunctional_wot M ξ)

/-- The finite sum is faithful on the positive corner under its support
projection. This is a local assertion even when the ambient algebra has no
faithful normal state. -/
theorem eq_zero_of_vectorMass_eq_zero (M : VonNeumannAlgebra H) (F : Finset H)
    {T : M.toStarSubalgebra} (hT : 0 ≤ T) (hTp : T ≤ support M F)
    (hm : vectorMass M F T = 0) : T = 0 := by
  have hT0 : 0 ≤ T.val := hT
  have hξ₀ (ξ : H) (hξ : ξ ∈ F) : (⟪T.val ξ, ξ⟫_ℂ).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun η _ =>
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).re_inner_nonneg_left η)).mp hm ξ hξ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT0
  have hkill (ξ : H) (hξ : ξ ∈ F) : T.val ξ = 0 := by
    have he := hξ₀ ξ hξ
    rw [hb, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      b.adjoint_inner_left] at he
    have he' : ‖b ξ‖ ^ 2 = (0 : ℝ) := by
      rwa [show (⟪b ξ, b ξ⟫_ℂ).re = ‖b ξ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (b ξ)] at he
    have hn := (norm_eq_zero (a := b ξ)).mp (sq_eq_zero_iff.mp he')
    rw [hb, mul_apply_eq_comp, hn, map_zero]
  have hk : supportSpace M F ≤ T.val.ker := by
    refine supportSpace_le ?_ T.val.isClosed_ker
    rintro z ⟨c, hc, ξ, hξ, rfl⟩
    change T.val (c ξ) = 0
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hc T.val T.property
    rw [show T.val (c ξ) = c (T.val ξ) from DFunLike.congr_fun hcomm ξ, hkill ξ hξ, map_zero]
  have hleft : T.val * (support M F).val = T.val :=
    ((support_isProjection M F).mul_right_and_mul_left_of_nonneg_of_le hT0 hTp).1
  apply Subtype.ext
  ext ξ
  change T.val ξ = 0
  rw [← hleft, mul_apply_eq_comp]
  apply hk
  rw [← support_range M F]
  exact ⟨ξ, rfl⟩

section Compression

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive functional loses at most a square-root error when compressed
by a projection of almost full mass. This estimate holds on the whole
operator norm ball and does not require the input to be an effect. -/
theorem norm_positive_projection_compression_error
    (φ : A →P[ℂ] ℂ) (e x : A) (he : IsStarProjection e) :
    ‖φ x - φ (e * x * e)‖ ≤
      (2 * (Real.sqrt ‖φ (1 - e)‖ * Real.sqrt ‖(φ : A →L[ℂ] ℂ)‖)) * ‖x‖ := by
  let c := 1 - e
  have hc : IsStarProjection c := he.one_sub
  let f : A →L[ℂ] ℂ := φ
  have hroot (z : A) : Real.sqrt ‖φ (star z * z)‖ ≤ Real.sqrt ‖f‖ * ‖z‖ := by
    have hz := f.le_opNorm (star z * z)
    rw [CStarRing.norm_star_mul_self, ← sq] at hz
    calc
      _ ≤ Real.sqrt (‖f‖ * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hz
      _ = _ := by rw [Real.sqrt_mul (norm_nonneg f), Real.sqrt_sq (norm_nonneg z)]
  have hcc : star c * c = c := by rw [hc.isSelfAdjoint.star_eq, hc.isIdempotentElem.eq]
  have hl : ‖φ (c * x)‖ ≤ Real.sqrt ‖φ c‖ * (Real.sqrt ‖f‖ * ‖x‖) := by
    calc
      _ = ‖φ (star c * x)‖ := by rw [hc.isSelfAdjoint.star_eq]
      _ ≤ Real.sqrt ‖φ (star c * c)‖ * Real.sqrt ‖φ (star x * x)‖ :=
        PositiveLinearMap.norm_map_star_mul_le φ c x
      _ ≤ _ := by rw [hcc]; exact mul_le_mul_of_nonneg_left (hroot x) (Real.sqrt_nonneg _)
  have hrz : ‖star x * e‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖star x‖ * ‖e‖ := norm_mul_le _ _
      _ ≤ ‖x‖ := by rw [norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) he.norm_le
  have hr : ‖φ (e * x * c)‖ ≤ Real.sqrt ‖φ c‖ * (Real.sqrt ‖f‖ * ‖x‖) := by
    calc
      _ = ‖φ (star (star x * e) * c)‖ := by rw [star_mul, he.isSelfAdjoint.star_eq, star_star]
      _ ≤ Real.sqrt ‖φ (star (star x * e) * (star x * e))‖ * Real.sqrt ‖φ (star c * c)‖ :=
        PositiveLinearMap.norm_map_star_mul_le φ (star x * e) c
      _ ≤ _ := by
        rw [hcc, mul_comm _ (Real.sqrt ‖φ c‖)]
        refine mul_le_mul_of_nonneg_left ((hroot (star x * e)).trans ?_) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hrz (Real.sqrt_nonneg _)
  have hdecomp : x - e * x * e = c * x + e * x * c := by
    dsimp only [c]
    simp only [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [← map_sub, hdecomp, map_add]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ _ := add_le_add hl hr
    _ = _ := by dsimp only [c, f]; ring

end Compression

end ExpectationGap.ConcreteFiniteVectorSupport
