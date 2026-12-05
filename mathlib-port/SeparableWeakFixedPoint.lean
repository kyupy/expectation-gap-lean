import MinimalCompactInvariant
import WeakOrbitCompactness
import CompactOrbitFixedPoint

/-! Ryll--Nardzewski for linear isometric actions in a separable Banach
space, via compactness of a minimal weak orbit. The group is arbitrary. -/

noncomputable section
open Set TopologicalSpace
namespace ExpectationGap.SeparableWeakFixedPoint

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [Group G]

local notation "W" => WeakSpace ℝ E
local notation "up" => toWeakSpace ℝ E

set_option maxHeartbeats 1500000 in
theorem exists_common_fixed
    (T : G → (E →ₗᵢ[ℝ] E)) (h1 : ∀ x, T 1 x = x)
    (hmul : ∀ i j x, T (i*j) x = T i (T j x))
    (hw : ∀ g, Continuous (fun x : W => up (T g ((toWeakSpace ℝ E).symm x))))
    (K : Set E) (hKne : K.Nonempty) (hKc : Convex ℝ K)
    (hKw : IsCompact (up '' K)) (hTK : ∀ g, MapsTo (T g) K K) :
    ∃ x ∈ K, ∀ g, T g x = x := by
  classical
  let Wact (g : G) (x : W) : W := up (T g ((toWeakSpace ℝ E).symm x))
  have hWM (g h : G) (x : W) : Wact (g*h) x = Wact g (Wact h x) := by
    simp only [Wact, hmul, LinearEquiv.symm_apply_apply]
  let invSet (C : Set W) : Prop := ∀ g, MapsTo (Wact g) C C
  have invInter (c : Set (Set W)) (hc : ∀ C ∈ c, invSet C) : invSet (⋂₀ c) :=
    fun g _ hx => mem_sInter.mpr fun C hC => hc C hC g (mem_sInter.mp hx C hC)
  have invK : invSet (up '' K) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨T g x,hTK g hx,by simp [Wact]⟩
  let P (C : Set W) : Prop := Convex ℝ C ∧ invSet C
  have pK : P (up '' K) := ⟨hKc.linear_image (toWeakSpace ℝ E).toLinearMap,invK⟩
  have hPI (c : Set (Set W)) (_ : c.Nonempty) (hc : ∀ C ∈ c, P C) : P (⋂₀ c) :=
    ⟨convex_sInter (fun C hC => (hc C hC).1), invInter c (fun C hC => (hc C hC).2)⟩
  obtain ⟨L,hLK,hLn,hLc,hLP,hLm⟩ :=
    ExpectationGap.MinimalCompactInvariant.exists_minimal (up '' K) hKw
      (hKne.image up) P pK hPI
  obtain ⟨V,hVL,hVn,hVc,hVI,hVm⟩ :=
    ExpectationGap.MinimalCompactInvariant.exists_minimal L hLc hLn invSet hLP.2
      (fun c _ hc => invInter c hc)
  let L₀ : Set E := up ⁻¹' L
  let V₀ : Set E := up ⁻¹' V
  have hLV : up '' L₀ = L := Set.image_preimage_eq _ (toWeakSpace ℝ E).surjective
  have hVV : up '' V₀ = V := Set.image_preimage_eq _ (toWeakSpace ℝ E).surjective
  have hL₀c : Convex ℝ L₀ := hLP.1.linear_preimage (toWeakSpace ℝ E).toLinearMap
  have hV₀n : V₀.Nonempty := by
    obtain ⟨y,hy⟩ := hVn
    exact ⟨(toWeakSpace ℝ E).symm y,by simpa [V₀] using hy⟩
  have hV₀w : IsCompact (up '' V₀) := hVV.symm ▸ hVc
  have vmem (x : W) : x ∈ (up '' V₀ : Set W) ↔ x ∈ V := by rw [hVV]
  let F (g : G) (x : (up '' V₀ : Set W)) : (up '' V₀ : Set W) :=
    ⟨Wact g x.val, (vmem _).2 (hVI g ((vmem _).1 x.property))⟩
  have hFc (g : G) : Continuous (F g) := (hw g).comp continuous_subtype_val |>.subtype_mk _
  have hFd (g : G) (x y : (up '' V₀ : Set W)) :
      dist ((toWeakSpace ℝ E).symm (F g x).val) ((toWeakSpace ℝ E).symm (F g y).val) =
        dist ((toWeakSpace ℝ E).symm x.val) ((toWeakSpace ℝ E).symm y.val) := by
    simpa only [F, Wact, LinearEquiv.symm_apply_apply] using
      (T g).isometry.dist_eq ((toWeakSpace ℝ E).symm x.val) ((toWeakSpace ℝ E).symm y.val)
  have visit (U : Set (up '' V₀ : Set W)) (hU : IsOpen U) (hUne : U.Nonempty)
      (x : (up '' V₀ : Set W)) : ∃ g, F g x ∈ U := by
    let O := Set.range (fun g => Wact g x.val)
    have hOV : O ⊆ V := by
      rintro _ ⟨g,rfl⟩
      exact hVI g ((vmem _).1 x.property)
    have hclV : closure O ⊆ V := closure_minimal hOV hVc.isClosed
    have hne : (closure O).Nonempty := ⟨Wact 1 x.val, subset_closure ⟨1,rfl⟩⟩
    have hInv : invSet (closure O) := by
      intro g a ha
      have hr : Wact g '' O ⊆ O := by
        rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
        exact ⟨g*h,hWM g h x.val⟩
      exact closure_mono hr ((hw g).continuousOn.image_closure ⟨a,ha,rfl⟩)
    have he : closure O = V := hVm _ hclV hne (hVc.of_isClosed_subset isClosed_closure hclV) hInv
    have hdr : Dense (Set.range (fun g => F g x)) := by
      intro y
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      change y.val ∈ closure (Subtype.val '' Set.range (fun g => F g x))
      have hio : Subtype.val '' Set.range (fun g => F g x) = O := by
        ext a
        constructor
        · rintro ⟨_,⟨g,rfl⟩,rfl⟩
          exact ⟨g,rfl⟩
        · rintro ⟨g,rfl⟩
          exact ⟨F g x,⟨g,rfl⟩,rfl⟩
      rw [hio, he]
      exact (vmem _).1 y.property
    obtain ⟨z,hz,⟨g,rfl⟩⟩ := hdr.inter_open_nonempty U hU hUne
    exact ⟨g,hz⟩
  have hV₀c : IsCompact V₀ :=
    ExpectationGap.WeakOrbitCompactness.compact_of_weakCompact_minimal_isometric
      V₀ hV₀n hV₀w F hFc hFd visit
  have subset₀ : V₀ ⊆ L₀ := hVL
  have hk₀ : IsCompact (up '' L₀) := hLV.symm ▸ hLc
  have hInvL (g : G) : MapsTo (T g) L₀ L₀ := by
    intro x hx
    change up x ∈ L at hx
    change up (T g x) ∈ L
    simpa only [Wact, LinearEquiv.symm_apply_apply] using hLP.2 g hx
  have hInvV (g : G) : MapsTo (T g) V₀ V₀ := by
    intro x hx
    change up x ∈ V at hx
    change up (T g x) ∈ V
    simpa only [Wact, LinearEquiv.symm_apply_apply] using hVI g hx
  have hSurV (g : G) : SurjOn (T g) V₀ V₀ := by
    intro x hx
    refine ⟨T g⁻¹ x,hInvV _ hx,?_⟩
    rw [← hmul, mul_inv_cancel, h1]
  have hLmin (C : Set E) (hCL : C ⊆ L₀) (hCne : C.Nonempty) (hCc : Convex ℝ C)
      (hCw : IsCompact (up '' C)) (hCi : ∀ g, MapsTo (T g) C C) : C = L₀ := by
    apply Set.image_injective.mpr (toWeakSpace ℝ E).injective
    rw [hLV]
    refine hLm _ ?_ (hCne.image up) hCw ⟨hCc.linear_image (toWeakSpace ℝ E).toLinearMap,?_⟩
    · exact hLV ▸ Set.image_mono hCL
    · rintro g _ ⟨x,hx,rfl⟩
      exact ⟨T g x,hCi _ hx,by simp [Wact]⟩
  obtain ⟨x,hx,hfix⟩ :=
    ExpectationGap.CompactOrbitFixedPoint.exists_fixed_of_minimal_weaklyCompact_of_normCompact
      T L₀ V₀ hL₀c hk₀ subset₀ hV₀n hV₀c (fun g => ⟨hInvV g,hSurV g⟩) hLmin hInvL
  obtain ⟨y,hy,hxy⟩ := hLK hx
  exact ⟨x, ((toWeakSpace ℝ E).injective hxy : y = x) ▸ hy, hfix⟩

end ExpectationGap.SeparableWeakFixedPoint
#print axioms ExpectationGap.SeparableWeakFixedPoint.exists_common_fixed
