import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-! Baire-category upgrading of a minimal weak orbit from weak compactness
to norm compactness in a separable Banach space. The minimal action is
spelled as visiting every nonempty relatively open set. -/

noncomputable section
open Set TopologicalSpace

namespace ExpectationGap.WeakOrbitCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E]

omit [CompleteSpace E] [SeparableSpace E] in
private theorem weak_image_closedBall (y : E) (r : ℝ) :
    IsClosed ((toWeakSpace ℝ E) '' Metric.closedBall y r) := by
  have h := (convex_closedBall y r).toWeakSpace_closure ℝ
  rw [Metric.isClosed_closedBall.closure_eq] at h
  rw [h]
  exact isClosed_closure

set_option maxHeartbeats 1200000 in
theorem compact_of_weakCompact_minimal_isometric
    {ι : Type*} (S : Set E) (hne : S.Nonempty) (hS : IsCompact ((toWeakSpace ℝ E) '' S))
    (A : ι → ((toWeakSpace ℝ E) '' S : Set (WeakSpace ℝ E)) →
      ((toWeakSpace ℝ E) '' S : Set (WeakSpace ℝ E)))
    (hA : ∀ i, Continuous (A i))
    (hdist : ∀ i x y,
      dist ((toWeakSpace ℝ E).symm (A i x).val) ((toWeakSpace ℝ E).symm (A i y).val) =
        dist ((toWeakSpace ℝ E).symm x.val) ((toWeakSpace ℝ E).symm y.val))
    (hvisit : ∀ (U : Set ((toWeakSpace ℝ E) '' S : Set (WeakSpace ℝ E))),
      IsOpen U → U.Nonempty → ∀ x, ∃ i, A i x ∈ U) : IsCompact S := by
  classical
  let J := ((toWeakSpace ℝ E) '' S : Set (WeakSpace ℝ E))
  let n : J → E := fun x => (toWeakSpace ℝ E).symm x.val
  have hneJ : Nonempty J := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨⟨toWeakSpace ℝ E x, ⟨x,hx,rfl⟩⟩⟩
  let : CompactSpace J := isCompact_iff_compactSpace.mp hS
  have hclosed : IsClosed S := by
    have hi : IsClosed (toWeakSpace ℝ E ⁻¹' J) := hS.isClosed.preimage
      (map_continuous (toWeakSpaceCLM ℝ E))
    simpa only [J, Set.preimage_image_eq _ (toWeakSpace ℝ E).injective] using hi
  refine (Metric.totallyBounded_iff.mpr ?_).isCompact_of_isClosed hclosed
  intro ε hε
  let f (k : ℕ) : Set J := Subtype.val ⁻¹' ((toWeakSpace ℝ E) '' Metric.closedBall (denseSeq E k) (ε/4))
  have hfc (k : ℕ) : IsClosed (f k) := (weak_image_closedBall _ _).preimage continuous_subtype_val
  have hfu : (⋃ k, f k) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) (n x) (ε/4) (by linarith)
    exact mem_iUnion.mpr ⟨k,n x, Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hk.le),
      (toWeakSpace ℝ E).apply_symm_apply x.val⟩
  obtain ⟨k,hk⟩ := nonempty_interior_of_iUnion_of_closed hfc hfu
  let U := interior (f k)
  have hdiam (x y : J) (hx : x ∈ U) (hy : y ∈ U) : dist (n x) (n y) < ε := by
    have hDist (z : J) (hz : z ∈ U) : dist (n z) (denseSeq E k) ≤ ε/4 := by
      obtain ⟨b,hb,hbz⟩ := interior_subset hz
      have hnz : b = n z := (toWeakSpace ℝ E).injective
        (hbz.trans ((toWeakSpace ℝ E).apply_symm_apply z.val).symm)
      rwa [← hnz]
    exact (dist_triangle_right (n x) (n y) (denseSeq E k)).trans_lt
      (by linarith [hDist x hx, hDist y hy])
  let V (i : ι) : Set J := A i ⁻¹' U
  have hV : univ ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i,hi⟩ := hvisit U isOpen_interior hk x
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V
    (fun i => isOpen_interior.preimage (hA i)) hV
  let JF := {i // i ∈ F ∧ (V i).Nonempty}
  let c (i : JF) : E := n (Classical.choose i.property.2)
  have : Finite JF := Finite.of_injective (fun i : JF => (⟨i.val,i.property.1⟩ : F)) fun _ _ h =>
    Subtype.ext (congrArg (fun x : F => x.val) h)
  refine ⟨range c, finite_range _, ?_⟩
  intro a ha
  let x : J := ⟨toWeakSpace ℝ E a,⟨a,ha,rfl⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF (mem_univ x))
  obtain ⟨hiF,hix⟩ := mem_iUnion.mp hi
  let ii : JF := ⟨i,hiF,⟨x,hix⟩⟩
  let y : J := Classical.choose ii.property.2
  have hy : y ∈ V i := Classical.choose_spec ii.property.2
  have hh := hdiam (A i x) (A i y) hix hy
  have hh' : dist a (c ii) < ε := by
    rw [show a = n x from ((toWeakSpace ℝ E).symm_apply_apply a).symm]
    exact (hdist i x y) ▸ hh
  exact mem_iUnion.mpr ⟨c ii, mem_iUnion.mpr ⟨⟨ii,rfl⟩, hh'⟩⟩

end ExpectationGap.WeakOrbitCompactness
