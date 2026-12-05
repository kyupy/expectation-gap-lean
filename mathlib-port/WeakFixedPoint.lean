import SeparableWeakFixedPoint
import WeakSubmoduleEmbedding
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Membership

/-! General linear-isometric fixed point theorem: reduce finite sets of
constraints to the separable closed linear span of a countable orbit. -/

noncomputable section
open Set Topology TopologicalSpace
open scoped Pointwise

namespace ExpectationGap.WeakFixedPoint

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Group G]

private theorem countable_generated (s : Set G) (hs : s.Countable) :
    (Subgroup.closure s : Set G).Countable := by
  have hi : (s⁻¹ : Set G).Countable := by
    have h := hs.image (fun a => a⁻¹)
    simpa only [Set.image_inv_eq_inv] using h
  have : Countable ↥(s ∪ s⁻¹) := (hs.union hi).to_subtype
  have : Countable (FreeMonoid ↥(s ∪ s⁻¹)) := .of_equiv _ FreeMonoid.toListEquiv.symm
  have he : (Subgroup.closure s : Set G) =
      Set.range (FreeMonoid.lift ((↑) : ↥(s ∪ s⁻¹) → G)) := by
    change ((Subgroup.closure s).toSubmonoid : Set G) = _
    rw [Subgroup.closure_toSubmonoid, Submonoid.closure_eq_mrange, MonoidHom.coe_mrange]
  rw [he]
  exact Set.countable_range _

theorem exists_common_fixed
    (T : G → (E →ₗᵢ[ℝ] E)) (h1 : ∀ x, T 1 x = x)
    (hmul : ∀ i j x, T (i*j) x = T i (T j x))
    (K : Set E) (hKne : K.Nonempty) (hKc : Convex ℝ K)
    (hKw : IsCompact ((toWeakSpace ℝ E) '' K)) (hTK : ∀ g, MapsTo (T g) K K) :
    ∃ x ∈ K, ∀ g, T g x = x := by
  classical
  let up := toWeakSpace ℝ E
  let Wact := fun (g : G) (x : WeakSpace ℝ E) =>
    ExpectationGap.WeakSubmoduleEmbedding.weakMap (T g).toContinuousLinearMap x
  have hw (g : G) : Continuous (Wact g) :=
    ExpectationGap.WeakSubmoduleEmbedding.continuous_weakMap _
  let C (g : G) := {x | Wact g x = x}
  have hCc (g : G) : IsClosed (C g) := isClosed_eq (hw g) continuous_id
  suffices h : ((up '' K) ∩ ⋂ g, C g).Nonempty by
    obtain ⟨_,⟨x,hx,rfl⟩,hf⟩ := h
    exact ⟨x,hx,fun g => up.injective (mem_iInter.mp hf g)⟩
  by_contra hn
  obtain ⟨s,hs⟩ := hKw.elim_finite_subfamily_closed C hCc
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨x₀,hx₀⟩ := hKne
  let H := Subgroup.closure (s : Set G)
  have : Countable H := (countable_generated _ s.countable_toSet).to_subtype
  let X : Set E := Set.range (fun g : H => T g.val x₀)
  let p₀ := Submodule.span ℝ X
  let p := p₀.topologicalClosure
  have hpcl : IsClosed (p : Set E) := p₀.isClosed_topologicalClosure
  have : IsClosed (p : Set E) := hpcl
  have : CompleteSpace ↥p := IsClosed.completeSpace_coe
  have hX : X.Countable := Set.countable_range _
  have : SeparableSpace ↥p := (hX.isSeparable.span (R := ℝ)).closure.separableSpace
  have hp₀ (g : H) : MapsTo (T g.val) (p₀ : Set E) (p₀ : Set E) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨h,rfl⟩
      rw [← hmul]
      exact Submodule.subset_span ⟨g*h,rfl⟩
    · simpa only [map_zero,SetLike.mem_coe] using p₀.zero_mem
    · intro x y _ _ hx hy
      simpa only [map_add,SetLike.mem_coe] using p₀.add_mem hx hy
    · intro r x _ hx
      simpa only [map_smul,SetLike.mem_coe] using p₀.smul_mem r hx
  have hp (g : H) : MapsTo (T g.val) (p : Set E) (p : Set E) := by
    intro x hx
    change x ∈ closure (p₀ : Set E) at hx
    change T g.val x ∈ closure (p₀ : Set E)
    exact closure_mono (hp₀ g).image_subset
      ((T g.val).continuous.continuousOn.image_closure ⟨x,hx,rfl⟩)
  let R (g : H) : (↥p →ₗᵢ[ℝ] ↥p) :=
    { toLinearMap := (T g.val).toLinearMap.restrict (hp g)
      norm_map' := fun x => (T g.val).norm_map x.val }
  have hR1 (x : p) : R 1 x = x := Subtype.ext (h1 x.val)
  have hRm (g h : H) (x : p) : R (g*h) x = R g (R h x) :=
    Subtype.ext (hmul g.val h.val x.val)
  let L : Set p := p.subtypeL ⁻¹' K
  have hLn : L.Nonempty := by
    have hs₀ : x₀ ∈ X := ⟨1,h1 x₀⟩
    exact ⟨⟨x₀,p₀.le_topologicalClosure (Submodule.subset_span hs₀)⟩,hx₀⟩
  have hLc : Convex ℝ L := hKc.linear_preimage p.subtype
  have hLI (g : H) : MapsTo (R g) L L := fun x hx => hTK g.val hx
  let J := ExpectationGap.WeakSubmoduleEmbedding.weakSubtype p
  have hIm : J '' ((toWeakSpace ℝ ↥p) '' L) = up '' K ∩ up '' (p : Set E) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨⟨y.val,hy,rfl⟩,⟨y.val,y.property,rfl⟩⟩
    · rintro ⟨⟨y,hy,rfl⟩,⟨z,hz,he⟩⟩
      have hzy := up.injective he
      subst z
      exact ⟨toWeakSpace ℝ ↥p ⟨y,hz⟩,⟨⟨y,hz⟩,hy,rfl⟩,rfl⟩
  have hPclosed : IsClosed (up '' (p : Set E)) := by
    have h := p.convex.toWeakSpace_closure ℝ
    rw [hpcl.closure_eq] at h
    rw [h]
    exact isClosed_closure
  have hLw : IsCompact ((toWeakSpace ℝ ↥p) '' L) := by
    apply (ExpectationGap.WeakSubmoduleEmbedding.isEmbedding_weakSubtype p).isCompact_iff.mpr
    rw [hIm]
    exact hKw.inter_right hPclosed
  obtain ⟨x,hx,hxf⟩ := ExpectationGap.SeparableWeakFixedPoint.exists_common_fixed
    R hR1 hRm (fun g => ExpectationGap.WeakSubmoduleEmbedding.continuous_weakMap
      (R g).toContinuousLinearMap) L hLn hLc hLw hLI
  apply (Set.disjoint_left.mp hs) (a := up x.val) ⟨x.val,hx,rfl⟩
  refine mem_iInter.mpr fun g => mem_iInter.mpr fun hg => ?_
  have gh : g ∈ H := Subgroup.subset_closure hg
  exact congrArg up (congrArg Subtype.val (hxf ⟨g,gh⟩))

end ExpectationGap.WeakFixedPoint
#print axioms ExpectationGap.WeakFixedPoint.exists_common_fixed
