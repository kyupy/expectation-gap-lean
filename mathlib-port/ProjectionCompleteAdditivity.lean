import YeadonUniformProjectionDecay

noncomputable section
open Set Filter Topology
open scoped Classical ComplexOrder InnerProductSpace
namespace ExpectationGap.ProjectionCompleteAdditivity
open ConcreteVectorState CentralSupport
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 65000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a set of disjoint represented projections the unconditional
scalar sum is its value on the genuine closed join. -/
theorem hasSum_cover_of_decay (M : VonNeumannAlgebra H)
    (g : M.toStarSubalgebra →L[ℂ] ℂ)
    (C : Set (H →L[ℂ] H)) (hm : C ⊆ M) (hp : ∀ x ∈ C, IsStarProjection x)
    (ho : C.Pairwise fun x y => x*y=0)
    (hdec : ∀ p : Finset C → M.toStarSubalgebra, (∀ i, IsStarProjection (p i)) →
      Antitone p → IsGLB (range p) 0 → Tendsto (fun i => g (p i)) atTop (𝓝 0)) :
    HasSum (fun x : C => g ⟨x.val,hm x.property⟩)
      (g ⟨coverProjection C,coverProjection_mem M hm⟩) := by
  let P (x : C) : M.toStarSubalgebra := ⟨x.val,hm x.property⟩
  let Q : M.toStarSubalgebra := ⟨coverProjection C,coverProjection_mem M hm⟩
  let S (F : Finset C) := ∑ x ∈ F, P x
  let d (F : Finset C) := Q-S F
  have hi (x : C) : star x.val*x.val=x.val := by
    rw [(hp x.val x.property).isSelfAdjoint.star_eq,(hp x.val x.property).isIdempotentElem.eq]
  have hcube (x) (hx : x ∈ C) : x*star x*x=x := by
    simp only [(hp x hx).isSelfAdjoint.star_eq,(hp x hx).isIdempotentElem.eq]
  have horth : C.Pairwise (fun x y => (star x*x)*(star y*y)=0) := by
    intro x hx y hy hxy
    rw [hi ⟨x,hx⟩,hi ⟨y,hy⟩]
    exact ho hx hy hxy
  have hS (F : Finset C) : (S F).val=finiteSupport C F := by
    change M.toStarSubalgebra.subtype (∑ x ∈ F, P x) = ∑ x ∈ F, star x.val*x.val
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (hi x).symm
  have hsP (F : Finset C) : IsStarProjection (S F).val :=
    hS F ▸ finiteSupport_projection hcube horth F
  have hQP (x : C) : Q.val*x.val=x.val := by
    simpa only [Q,hi x] using coverProjection_mul_initial (C := C) x.property
  have hQS (F : Finset C) : Q.val*(S F).val=(S F).val := by
    rw [hS,finiteSupport,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hi,hQP]
  have hd (F : Finset C) : IsStarProjection (d F) := by
    have ha : IsStarProjection (d F).val := (hsP F).sub_of_mul_eq_right (coverProjection_projection C) (hQS F)
    exact ⟨Subtype.ext ha.isIdempotentElem.eq,Subtype.ext ha.isSelfAdjoint.star_eq⟩
  have hanti : Antitone d := by
    intro F G hFG
    change Q - S G ≤ Q - S F
    apply sub_le_sub_left
    apply Finset.sum_le_sum_of_subset_of_nonneg hFG
    exact fun x _ _ => (hp x.val x.property).nonneg
  have hglb : IsGLB (range d) 0 := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨F,rfl⟩
      exact (hd F).nonneg
    · intro b hb
      have hw : Tendsto (fun F => ContinuousLinearMapWOT.ofCLM (d F).val) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (0 : H →L[ℂ] H))) := by
        apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
        intro x y
        apply Filter.Tendsto.inner tendsto_const_nhds
        change Tendsto (fun F => Q.val x - (S F).val x) atTop (𝓝 0)
        simp only [hS]
        simpa only [Q,sub_self] using (finiteSupport_tendsto_apply hcube horth x).const_sub (coverProjection C x)
      exact (DecreasingEffects.isClosed_operator_ge b.val).mem_of_tendsto hw
        (.of_forall fun F => hb (mem_range_self F))
  have hh := hdec d hd hanti hglb
  change Tendsto (fun F : Finset C => ∑ x ∈ F, g (P x)) atTop (𝓝 (g Q))
  simpa only [d,S,map_sub,map_sum,sub_sub_cancel,sub_zero] using hh.const_sub (g Q)

end ExpectationGap.ProjectionCompleteAdditivity
#print axioms ExpectationGap.ProjectionCompleteAdditivity.hasSum_cover_of_decay
