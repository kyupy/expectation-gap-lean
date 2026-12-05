import ConcreteProjectionSystem
import ProjectionCompleteAdditivity
import ConcreteNormalJordan

/-! Convert vanishing on decreasing projection nets into exact complete
additivity over the typed geometric projection system. -/
noncomputable section
open Set Filter Topology
open scoped ComplexOrder

namespace ExpectationGap.ProjectionAdditivityAdapter
open ConcreteProjectionSystem ProjectionDominatedCover ConcreteVectorState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

def opsIndex {M : VonNeumannAlgebra H} (S : Set (Proj M)) : S ≃ ops S :=
  Equiv.ofBijective (fun x => ⟨x.val.val.val,⟨x.val,x.property,rfl⟩⟩)
    ⟨by
      intro a b h
      have hv : a.val.val.val = b.val.val.val := congrArg (fun z : ops S => z.val) h
      have h₁ : a.val.val = b.val.val := Subtype.ext hv
      have h₂ : a.val = b.val := Subtype.ext h₁
      exact Subtype.ext h₂
    , by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩

def ProjectionDecay (M : VonNeumannAlgebra H) (g : M.toStarSubalgebra →L[ℂ] ℂ)
    (ι : Type*) [Preorder ι] : Prop :=
  ∀ p : ι → M.toStarSubalgebra, (∀ i, IsStarProjection (p i)) →
    Antitone p → IsGLB (range p) 0 → Tendsto (fun i => g (p i)) atTop (𝓝 0)

theorem hasSum_typed_cover (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (S : Set (Proj M)) (hs : S.Pairwise (system M).orth)
    (hdec : ProjectionDecay M f (Finset (ops S))) :
    HasSum (fun x : S => f x.val.val) (f ((system M).cover S).val) := by
  have hfam : ∀ x ∈ ops S, IsStarProjection x := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property.map M.toStarSubalgebra.subtype
  have ho : (ops S).Pairwise fun x y => x*y=0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg Subtype.val (hs hx hy (fun h => hxy (congrArg (fun p : Proj M => p.val.val) h)))
  exact (opsIndex S).hasSum_iff.mpr
    (ProjectionCompleteAdditivity.hasSum_cover_of_decay M f _ (ops_subset M S) hfam ho hdec)

theorem additive_re_of_projectionDecay (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hdec : ∀ S : Set (Proj M), ProjectionDecay M f (Finset (ops S))) :
    Additive (system M) (fun p => (f p.val).re) := by
  intro S hs
  exact (Complex.reCLM.hasSum (hasSum_typed_cover M f S hs (hdec S)))

theorem projectionDecay_of_normal (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : Candidate2ConcreteNormalJordan.IsUltraweak M f)
    (ι : Type*) [Preorder ι] : ProjectionDecay M f ι := by
  intro p hp ha hglb
  have hb (i : ι) : p i ≤ 1 := sub_nonneg.mp (hp i).one_sub.nonneg
  have h := DecreasingEffects.tendsto_ultraweak_zero_atTop M p ha hb hglb
  have ht := (@Continuous.tendsto _ _ (ultraweakTopology M) _ _ hf (normToWOT M 0)).comp h
  change Tendsto (fun i => f (p i)) atTop (𝓝 (f 0)) at ht
  rwa [map_zero] at ht

end ExpectationGap.ProjectionAdditivityAdapter
#print axioms ExpectationGap.ProjectionAdditivityAdapter.additive_re_of_projectionDecay
