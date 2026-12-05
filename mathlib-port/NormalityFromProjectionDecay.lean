import ProjectionAdditivityAdapter
import PositiveOrthogonalCoverDecay
import LocalProjectionDominationDecay
import ConcretePositiveOrderNormality

/-! A positive scalar functional on a concrete von Neumann algebra with
a faithful normal state is normal if it vanishes on descending projection
nets with infimum zero. All intermediate local dominations are constructed. -/
noncomputable section
open Set Filter Topology
open scoped ComplexOrder

namespace ExpectationGap.NormalityFromProjectionDecay
open ConcreteVectorState ConcreteProjectionSystem ProjectionAdditivityAdapter ProjectionDominatedCover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

private theorem decay_from_good_cover (M : VonNeumannAlgebra H)
    (f φ : M.toStarSubalgebra →P[ℂ] ℂ)
    (hφ : Candidate2ConcreteNormalJordan.IsUltraweak M φ)
    (S : Set (Proj M))
    (hS : ∀ p ∈ S, p ≠ ⊥ ∧ Good (fun q => (f q.val).re) (fun q => (φ q.val).re) p)
    (horth : S.Pairwise (system M).orth)
    (hsum : HasSum (fun j : S => f j.val.val) (f 1))
    {ι : Type*} [Preorder ι] (a : ι → M.toStarSubalgebra)
    (ha : Antitone a) (ha1 : ∀ i, a i ≤ 1) (hlb : IsGLB (range a) 0) :
    Tendsto (fun i => f (a i)) atTop (𝓝 0) := by
  apply PositiveOrthogonalCoverDecay.tendsto_of_orthogonal_cover (e := fun j : S => j.val.val)
    f (fun j => j.val.property) (fun j k h => horth j.property k.property (fun e => h (Subtype.ext e)))
    hsum a (fun i => hlb.1 (mem_range_self i)) ha1
  intro j
  obtain ⟨C,_,hC⟩ := (hS j.val j.property).2
  exact LocalProjectionDominationDecay.tendsto_compression M f φ hφ j.val.val j.val.property C
    (fun p hp hle => hC ⟨p,hp⟩ hle) a ha ha1 hlb

theorem normal_of_projection_decay (M : VonNeumannAlgebra H)
    (f φ : M.toStarSubalgebra →P[ℂ] ℂ)
    (hφ : Candidate2ConcreteNormalJordan.IsUltraweak M φ)
    (hfaithful : ∀ a : M.toStarSubalgebra, 0 ≤ a → φ a = 0 → a = 0)
    (hf : ∀ S : Set (Proj M), ProjectionDecay M (f : M.toStarSubalgebra →L[ℂ] ℂ)
      (Finset (ops S))) :
    Candidate2ConcreteNormalJordan.IsUltraweak M f := by
  classical
  let m (p : Proj M) := (f p.val).re
  let n (p : Proj M) := (φ p.val).re
  have hφSL : Candidate2ConcreteNormalJordan.IsUltraweak M
      (φ : M.toStarSubalgebra →L[ℂ] ℂ) := hφ
  have hmap := additive_re_of_projectionDecay M (f : M.toStarSubalgebra →L[ℂ] ℂ) hf
  have hcompare := additive_re_of_projectionDecay M _
    (fun S => projectionDecay_of_normal M _ hφSL (Finset (ops S)))
  have hm0 : m ⊥ = 0 := by change (f 0).re = 0; rw [map_zero, Complex.zero_re]
  have hn0 : n ⊥ = 0 := by change (φ 0).re = 0; rw [map_zero, Complex.zero_re]
  have hnpos (p : Proj M) (hp : p ≠ ⊥) : 0 < n p := by
    have hpos := Complex.nonneg_iff.mp (φ.map_nonneg p.property.nonneg)
    refine lt_of_le_of_ne hpos.1 fun he => hp (Subtype.ext (hfaithful p.val p.property.nonneg ?_))
    exact Complex.ext he.symm hpos.2.symm
  obtain ⟨S,hS,horth,hcover⟩ :=
    good_cover (system M) m n hmap hcompare hm0 hn0 hnpos
  have hsum := hasSum_typed_cover M (f : M.toStarSubalgebra →L[ℂ] ℂ) S horth (hf S)
  have hsum' : HasSum (fun j : S => f j.val.val) (f 1) := by
    rw [hcover] at hsum
    exact hsum
  exact ConcretePositiveOrderNormality.continuous_ultraweak_of_orderDecay M f
    (decay_from_good_cover M f φ hφ S hS horth hsum')
    (decay_from_good_cover M f φ hφ S hS horth hsum')

end ExpectationGap.NormalityFromProjectionDecay
#print axioms ExpectationGap.NormalityFromProjectionDecay.normal_of_projection_decay
