import Mathlib.Algebra.Order.Star.Conjugate
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-!
# Conjugation of descending effect nets

The argument works in any unital C*-algebra with its positive order.
Conjugation by a possibly singular effect preserves an existing greatest
lower bound of zero. We use invertible perturbations and norm estimates,
without representing the algebra on a Hilbert space.
-/

open Filter
open scoped Topology

namespace Candidate2EffectOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A uniform norm estimate when the conjugating factor is lifted by a scalar. -/
theorem conjugation_perturbation (a x : A) (ha : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ‖a * x * a - (a + algebraMap ℝ A ε) * x * (a + algebraMap ℝ A ε)‖ ≤ 2 * ε + ε ^ 2 := by
  let t : A := algebraMap ℝ A ε
  have hunit : ‖(1 : A)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ zero_le_one).mpr le_rfl
  have ht : ‖t‖ ≤ ε := by
    dsimp only [t]
    rw [norm_algebraMap, Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_right hε hunit
  have hat : ‖a + t‖ ≤ 1 + ε := (norm_add_le _ _).trans (add_le_add ha ht)
  change ‖a * x * a - (a + t) * x * (a + t)‖ ≤ 2 * ε + ε ^ 2
  rw [norm_sub_rev, show (a + t) * x * (a + t) - a * x * a =
    t * x * a + (a + t) * x * t by noncomm_ring]
  have hb (p q r : A) : ‖p * q * r‖ ≤ ‖p‖ * ‖q‖ * ‖r‖ :=
    (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  calc
    _ ≤ ‖t * x * a‖ + ‖(a + t) * x * t‖ := norm_add_le _ _
    _ ≤ ‖t‖ * ‖x‖ * ‖a‖ + ‖a + t‖ * ‖x‖ * ‖t‖ := add_le_add (hb _ _ _) (hb _ _ _)
    _ ≤ ε * 1 * 1 + (1 + ε) * 1 * ε := by gcongr
    _ = _ := by ring

/-- Conjugation by an effect preserves zero as the greatest lower bound
of an arbitrary family of effects. No order on the index type is needed. -/
theorem conjugated_isGLB_zero {ι : Type*} (x : ι → A) (hx1 : ∀ i, x i ≤ 1)
    (hx : IsGLB (Set.range x) 0) (a : A) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsGLB (Set.range (fun i ↦ a * x i * a)) 0 := by
  have ha := IsSelfAdjoint.of_nonneg ha0
  have hx0 (i : ι) : 0 ≤ x i := hx.1 (Set.mem_range_self i)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    simpa only [ha.star_eq] using star_right_conjugate_nonneg (hx0 i) a
  · intro y hy
    have hbound (ε : ℝ) (hε : 0 < ε) : y ≤ algebraMap ℝ A (2 * ε + ε ^ 2) := by
      let b : A := a + algebraMap ℝ A ε
      let δ : A := algebraMap ℝ A (2 * ε + ε ^ 2)
      have hb : IsStrictlyPositive b := (isStrictlyPositive_algebraMap hε).nonneg_add ha0
      have hbsa := IsSelfAdjoint.of_nonneg hb.nonneg
      have hbglb : IsGLB (Set.range (fun i ↦ b * x i * b)) 0 := by
        simpa only [← Set.range_comp', hbsa.star_eq, mul_zero, zero_mul] using
          hx.conjugate_star_right_of_isUnit hb.isUnit
      apply sub_nonpos.mp
      apply hbglb.2
      rintro _ ⟨i, rfl⟩
      have hd : IsSelfAdjoint (a * x i * a - b * x i * b) :=
        ((IsSelfAdjoint.of_nonneg (hx0 i)).conjugate_self ha).sub
          ((IsSelfAdjoint.of_nonneg (hx0 i)).conjugate_self hbsa)
      have hnorm : ‖a * x i * a - b * x i * b‖ ≤ 2 * ε + ε ^ 2 :=
        conjugation_perturbation a (x i)
          ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).mpr ha1)
          ((CStarAlgebra.norm_le_one_iff_of_nonneg (x i) (hx0 i)).mpr (hx1 i)) ε hε.le
      have hδ : a * x i * a - b * x i * b ≤ δ :=
        (hd.le_algebraMap_norm_self _).trans (algebraMap_mono A hnorm)
      exact sub_le_comm.mp ((sub_le_sub_right (hy (Set.mem_range_self i)) _).trans hδ)
    have hc : Continuous (fun ε : ℝ ↦ algebraMap ℝ A (2 * ε + ε ^ 2)) :=
      (continuous_algebraMap ℝ A).comp (by fun_prop : Continuous fun ε : ℝ ↦ 2 * ε + ε ^ 2)
    have ht : Tendsto (fun ε : ℝ ↦ algebraMap ℝ A (2 * ε + ε ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply ge_of_tendsto ht
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact hbound ε hε

/-- A descending effect net with greatest lower bound zero remains such
after compression by an effect. The index preorder is arbitrary. -/
theorem descending_effects_conjugated {ι : Type*} [Preorder ι] (x : ι → A)
    (hxanti : Antitone x) (hx1 : ∀ i, x i ≤ 1) (hx : IsGLB (Set.range x) 0)
    (a : A) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Antitone (fun i ↦ a * x i * a) ∧
      (∀ i, a * x i * a ∈ Set.Icc 0 1) ∧ IsGLB (Set.range (fun i ↦ a * x i * a)) 0 := by
  have ha := IsSelfAdjoint.of_nonneg ha0
  have hglb := conjugated_isGLB_zero x hx1 hx a ha0 ha1
  refine ⟨fun i j hij ↦ ha.conjugate_le_conjugate (hxanti hij), ?_, hglb⟩
  intro i
  refine ⟨hglb.1 (Set.mem_range_self i), ?_⟩
  calc
    _ ≤ a * 1 * a := ha.conjugate_le_conjugate (hx1 i)
    _ = a * a := by rw [mul_one]
    _ ≤ a := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha0
      ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).mpr ha1)
    _ ≤ 1 := ha1

end Candidate2EffectOrder
