import Mathlib.Algebra.Star.Orthogonal
import CentralSupportColumns

/-! Strong convergence of the directed net of finite sums of initial support
projections, and of the localized residual when their cover is the carrier. -/

open Set ContinuousLinearMap
open scoped BigOperators Topology InnerProduct InnerProductSpace CStarAlgebra

namespace ExpectationGap.CentralSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem sot_spanClosure_closed (G : Set H) : IsClosed (spanClosure G : Set H) :=
  Submodule.isClosed_topologicalClosure _

omit [CompleteSpace H] in
private theorem sot_subset_spanClosure (G : Set H) : G ⊆ spanClosure G :=
  (Submodule.subset_span.trans (Submodule.le_topologicalClosure _))

omit [CompleteSpace H] in
private theorem sot_spanClosure_le {G : Set H} {K : Submodule ℂ H}
    (h : G ⊆ K) (hK : IsClosed (K : Set H)) : spanClosure G ≤ K :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h) hK

private theorem sot_projection_fixes_of_range {p a : H →L[ℂ] H} (hp : IsStarProjection p)
    (ha : a.range ≤ p.range) : p * a = a := by
  ext x
  obtain ⟨y, hy⟩ := ha (show a x ∈ a.range from ⟨x, rfl⟩)
  change p (a x) = a x
  change p y = a x at hy
  rw [← hy]
  exact DFunLike.congr_fun hp.isIdempotentElem.eq y

section FinitePrefixes

open Filter

private theorem initial_projection {v : H →L[ℂ] H} (hv : v * star v * v = v) :
    IsStarProjection (star v * v) := by
  rw [isStarProjection_iff']
  constructor
  · calc
      (star v * v) * (star v * v) = star v * (v * star v * v) := by simp only [mul_assoc]
      _ = star v * v := congrArg (star v * ·) hv
  · simp [star_mul]

private theorem equal_projection_of_range_eq {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (he : p.range = q.range) : p = q := by
  have hpq := sot_projection_fixes_of_range hp he.ge
  have hqp := sot_projection_fixes_of_range hq he.le
  have hsp : p * q = p := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
      using congrArg star hqp
  exact hsp.symm.trans hpq

/-- The finite sum is over initial projections of the prefix;
the column indices are elements of the chosen cover set. -/
noncomputable def finiteSupport (C : Set (H →L[ℂ] H)) (F : Finset C) : H →L[ℂ] H :=
  ∑ v ∈ F, star v.val * v.val

theorem finiteSupport_projection {C : Set (H →L[ℂ] H)}
    (hcube : ∀ v ∈ C, v * star v * v = v)
    (horth : C.Pairwise fun v w => (star v * v) * (star w * w) = 0)
    (F : Finset C) : IsStarProjection (finiteSupport C F) := by
  apply IsStarProjection.sum (fun v _ => initial_projection (hcube v.val v.property))
  intro v _ w _ hne
  exact ((initial_projection (hcube v.val v.property)).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
    (initial_projection (hcube w.val w.property)).isSelfAdjoint).mpr
    (horth v.property w.property (fun h => hne (Subtype.ext h)))

private theorem finiteSupport_mul_initial {C : Set (H →L[ℂ] H)}
    (hcube : ∀ v ∈ C, v * star v * v = v)
    (horth : C.Pairwise fun v w => (star v * v) * (star w * w) = 0)
    {F : Finset C} {v : C} (hv : v ∈ F) :
    finiteSupport C F * (star v.val * v.val) = star v.val * v.val := by
  classical
  rw [finiteSupport, Finset.sum_mul, Finset.sum_eq_single_of_mem v hv]
  · exact (initial_projection (hcube v.val v.property)).isIdempotentElem.eq
  · intro w _ hne
    exact horth w.property v.property (fun h => hne (Subtype.ext h))

/-- The finite support sums converge strongly, along the actual directed net
of finite subsets, to the cover projection. This is not a sequence argument. -/
theorem finiteSupport_tendsto_apply {C : Set (H →L[ℂ] H)}
    (hcube : ∀ v ∈ C, v * star v * v = v)
    (horth : C.Pairwise fun v w => (star v * v) * (star w * w) = 0)
    (x : H) :
    Tendsto (fun F : Finset C => finiteSupport C F x) atTop (𝓝 (coverProjection C x)) := by
  classical
  let K (F : Finset C) := (finiteSupport C F).range
  have hF (F : Finset C) := finiteSupport_projection hcube horth F
  let : ∀ F : Finset C, CompleteSpace (K F) := fun F =>
    (hF F).isIdempotentElem.isClosed_range.completeSpace_coe
  let : CompleteSpace (⨆ F, K F).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hkmono : Monotone K := by
    intro F G hFG
    have hGF : finiteSupport C G * finiteSupport C F = finiteSupport C F := by
      change finiteSupport C G * (∑ v ∈ F, star v.val * v.val) = ∑ v ∈ F, star v.val * v.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => finiteSupport_mul_initial hcube horth (hFG hv)
    rintro _ ⟨x, rfl⟩
    exact ⟨finiteSupport C F x, DFunLike.congr_fun hGF x⟩
  have hspan : (⨆ F, K F).topologicalClosure = spanClosure (coverGenerators C) := by
    apply le_antisymm
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun F => ?_) (sot_spanClosure_closed _)
      rintro _ ⟨y, rfl⟩
      change (∑ v ∈ F, star v.val * v.val) y ∈ spanClosure (coverGenerators C)
      rw [sum_apply]
      exact sum_mem fun v _ => sot_subset_spanClosure _ ⟨v.val, v.property, y, rfl⟩
    · refine sot_spanClosure_le ?_ (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨v, hv, y, rfl⟩
      let w : C := ⟨v, hv⟩
      have hw : (star v * v) y ∈ K {w} := by
        exact ⟨y, by simp [finiteSupport, w]⟩
      exact (Submodule.le_topologicalClosure (⨆ F, K F)) ((le_iSup K ({w} : Finset C)) hw)
  have hPF (F : Finset C) : (K F).starProjection = finiteSupport C F := by
    exact equal_projection_of_range_eq isStarProjection_starProjection (hF F)
      (Submodule.range_starProjection _)
  have hPC : (⨆ F, K F).topologicalClosure.starProjection = coverProjection C := by
    apply equal_projection_of_range_eq isStarProjection_starProjection (coverProjection_projection C)
    rw [Submodule.range_starProjection, coverProjection_range, hspan]
  simpa only [hPF, hPC] using Submodule.starProjection_tendsto_closure_iSup K hkmono x

/-- When the cover exhausts the carrier, the localized ambient residual
(1−s_F) z tends strongly to zero. -/
theorem finiteResidual_tendsto_zero {C : Set (H →L[ℂ] H)} {z : H →L[ℂ] H}
    (hcube : ∀ v ∈ C, v * star v * v = v)
    (horth : C.Pairwise fun v w => (star v * v) * (star w * w) = 0)
    (hz : IsStarProjection z) (hCz : coverProjection C = z) (x : H) :
    Tendsto (fun F : Finset C => ((1 - finiteSupport C F) * z) x) atTop (𝓝 0) := by
  have hlim := finiteSupport_tendsto_apply hcube horth (z x)
  rw [hCz] at hlim
  have hzz : z (z x) = z x := DFunLike.congr_fun hz.isIdempotentElem.eq x
  rw [hzz] at hlim
  simpa only [sub_self, mul_apply_eq_comp, sub_apply, one_apply_eq_self] using
    (tendsto_const_nhds (x := z x)).sub hlim

end FinitePrefixes
end ExpectationGap.CentralSupport
