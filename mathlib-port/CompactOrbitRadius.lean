import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-! A norm compact set has a point of smaller enclosing radius in its convex
hull, unless its diameter is zero. The ambient norm need not be strictly convex.
This is the arithmetic step of the compact-orbit fixed point argument. -/

noncomputable section
open Set
open scoped BigOperators

namespace ExpectationGap.CompactOrbitRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_convexHull_radius_lt (S : Set E) (hS : IsCompact S) (hne : S.Nonempty)
    (d : ℝ) (hd : 0 < d) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d) :
    ∃ x ∈ convexHull ℝ S, ∃ r < d, ∀ y ∈ S, dist x y ≤ r := by
  classical
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S => Metric.ball (x : E) (d/2))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (by linarith)⟩)
  have hcover (y : E) (hy : y ∈ S) : ∃ i ∈ F, dist (i : E) y < d/2 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hF hy)
    obtain ⟨hiF, hiy⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, hiF, by simpa only [Metric.mem_ball, dist_comm] using hiy⟩
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨i0, hi0, _⟩ := hcover y0 hy0
  have hFne : F.Nonempty := ⟨i0,hi0⟩
  let w : ℝ := (F.card : ℝ)⁻¹
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hFne
  have hw : 0 < w := inv_pos.mpr hcard
  have hsum : ∑ i ∈ F, w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  let x : E := ∑ i ∈ F, w • (i : E)
  have hx : x ∈ convexHull ℝ S := (convex_convexHull ℝ S).sum_mem
    (fun _ _ => hw.le) hsum (fun i _ => subset_convexHull ℝ S i.property)
  let r := d - w * (d/2)
  have hr : r < d := sub_lt_self _ (mul_pos hw (by linarith))
  refine ⟨x, hx, r, hr, fun y hy => ?_⟩
  obtain ⟨i, hi, hiy⟩ := hcover y hy
  have he : x - y = ∑ j ∈ F, w • ((j : E) - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, x]
    rw [← Finset.sum_smul, hsum, one_smul]
  rw [dist_eq_norm, he]
  calc
    _ ≤ ∑ j ∈ F, ‖w • ((j : E) - y)‖ := norm_sum_le _ _
    _ = ∑ j ∈ F, w * dist (j : E) y := by simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hw, dist_eq_norm]
    _ ≤ ∑ j ∈ F, (w * d - if j = i then w * (d/2) else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hji
      · subst j
        nlinarith only [mul_le_mul_of_nonneg_left hiy.le hw.le]
      · simpa using mul_le_mul_of_nonneg_left (hdiam j j.property y hy) hw.le
    _ = r := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
      have hcw : (F.card : ℝ) * w = 1 := mul_inv_cancel₀ hcard.ne'
      rw [← mul_assoc, hcw, one_mul]

end ExpectationGap.CompactOrbitRadius
