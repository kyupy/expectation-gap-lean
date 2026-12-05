import CompactOrbitRadius
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-! A minimal weakly compact convex invariant set containing a nonempty
norm-compact invariant subset has a common fixed point. -/

noncomputable section
open Set

namespace ExpectationGap.CompactOrbitFixedPoint
open ExpectationGap.CompactOrbitRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weak_image_closedBall (y : E) (r : ℝ) :
    IsClosed ((toWeakSpace ℝ E) '' Metric.closedBall y r) := by
  have h := (convex_closedBall y r).toWeakSpace_closure ℝ
  rw [Metric.isClosed_closedBall.closure_eq] at h
  rw [h]
  exact isClosed_closure

set_option maxHeartbeats 900000 in
theorem exists_fixed_of_minimal_weaklyCompact_of_normCompact
    {ι : Type*} (T : ι → (E →ₗᵢ[ℝ] E)) (K S : Set E)
    (hK : Convex ℝ K) (hKw : IsCompact ((toWeakSpace ℝ E) '' K)) (hSK : S ⊆ K)
    (hSn : S.Nonempty) (hSc : IsCompact S)
    (hS : ∀ i, MapsTo (T i) S S ∧ SurjOn (T i) S S)
    (hmin : ∀ C : Set E, C ⊆ K → C.Nonempty → Convex ℝ C →
      IsCompact ((toWeakSpace ℝ E) '' C) → (∀ i, MapsTo (T i) C C) → C = K)
    (hTK : ∀ i, MapsTo (T i) K K) :
    ∃ x ∈ K, ∀ i, T i x = x := by
  by_cases h : S.Subsingleton
  · obtain ⟨x,hx⟩ := hSn
    exact ⟨x, hSK hx, fun i => h ((hS i).1 hx) hx⟩
  have hnt : S.Nontrivial := by
    by_contra hn
    apply h
    intro a ha b hb
    by_contra hab
    exact hn ⟨a,ha,b,hb,hab⟩
  have hd : 0 < Metric.diam S := Metric.diam_pos hnt hSc.isBounded
  obtain ⟨x, hx, r, hr, hxr⟩ := exists_convexHull_radius_lt S hSc hSn _ hd
    (fun a ha b hb => Metric.dist_le_diam_of_mem hSc.isBounded ha hb)
  let C := K ∩ ⋂ y : S, Metric.closedBall (y : E) r
  have hcx : x ∈ C := ⟨convexHull_min hSK hK hx,
    Set.mem_iInter.mpr fun y => hxr y y.property⟩
  have hcconv : Convex ℝ C := hK.inter (convex_iInter fun _ => convex_closedBall _ _)
  have hCw : IsCompact ((toWeakSpace ℝ E) '' C) := by
    have hid : (toWeakSpace ℝ E) '' C =
        ((toWeakSpace ℝ E) '' K) ∩ ⋂ y : S, ((toWeakSpace ℝ E) '' Metric.closedBall (y : E) r) := by
      ext z
      let z' := (toWeakSpace ℝ E).symm z
      have hz : (toWeakSpace ℝ E) z' = z := (toWeakSpace ℝ E).apply_symm_apply _
      have hmem (A : Set E) : z ∈ (toWeakSpace ℝ E) '' A ↔ z' ∈ A := by
        refine ⟨?_, fun hx => ⟨z',hx,hz⟩⟩
        rintro ⟨a,ha,haz⟩
        exact (show a = z' from (toWeakSpace ℝ E).injective (haz.trans hz.symm)) ▸ ha
      rw [hmem]
      simp only [C, Set.mem_inter_iff, Set.mem_iInter, hmem]
    rw [hid]
    exact hKw.inter_right (isClosed_iInter fun y => weak_image_closedBall (y : E) r)
  have hCi (i : ι) : MapsTo (T i) C C := by
    intro z hz
    refine ⟨hTK i hz.1, Set.mem_iInter.mpr fun y => ?_⟩
    obtain ⟨w, hw, hwy⟩ := (hS i).2 y.property
    have hwz : dist z w ≤ r := Set.mem_iInter.mp hz.2 ⟨w,hw⟩
    change dist (T i z) (y : E) ≤ r
    rw [← hwy, (T i).isometry.dist_eq]
    exact hwz
  have hCe : C = K := hmin C Set.inter_subset_left ⟨x,hcx⟩ hcconv hCw hCi
  have hr0 : 0 ≤ r := by
    obtain ⟨y,hy⟩ := hSn
    exact dist_nonneg.trans (hxr y hy)
  have hrD : Metric.diam S ≤ r :=
    Metric.diam_le_of_forall_dist_le hr0 fun a ha b hb => by
      have haC : a ∈ C := hCe.symm ▸ hSK ha
      exact Set.mem_iInter.mp haC.2 ⟨b,hb⟩
  exact False.elim (hr.not_ge hrD)

end ExpectationGap.CompactOrbitFixedPoint
