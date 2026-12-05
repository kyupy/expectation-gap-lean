import CentralSupportSOT
import WOTCompact

/-! Glue arbitrary orthogonal initial and final spaces in the original
concrete von Neumann algebra. The target and initial projections are
identified exactly; WOT compactness is not used to pass jointly through
multiplication. -/

noncomputable section
open ContinuousLinearMap Filter Set
open scoped Classical BigOperators Topology

namespace ExpectationGap.OrthogonalPartialIsometrySum
open CentralSupport

set_option maxHeartbeats 550000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "WOp" => H →WOT[ℂ] H

private theorem cube_star {w : Op} (h : w * star w * w = w) :
    star w * w * star w = star w := by
  simpa only [star_mul, star_star, mul_assoc] using congrArg star h

private theorem cube_right {w : Op} (h : w * star w * w = w) : w * (star w * w) = w := by
  rwa [← mul_assoc]

theorem orthogonal_final_star_mul {a b : Op} (ha : a * star a * a = a) (hb : b * star b * b = b)
    (h : (a * star a) * (b * star b) = 0) : star a * b = 0 := by
  calc
    star a * b = (star a * (a * star a)) * ((b * star b) * b) := by
      rw [← mul_assoc (star a) a, cube_star ha, hb]
    _ = star a * ((a * star a) * (b * star b)) * b := by simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- Any bounded map supported on the cover and acting as the identity on
each generating initial projection is the cover projection itself. -/
theorem eq_cover_of_fixed (C : Set Op) (T : Op) (hs : T * coverProjection C = T)
    (h : ∀ w ∈ C, T * (star w * w) = star w * w) : T = coverProjection C := by
  let p := coverProjection C
  have hk : spanClosure (coverGenerators C) ≤ (T - p).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (T - p).isClosed_ker
    apply Submodule.span_le.mpr
    rintro x ⟨w, hw, y, rfl⟩
    have hT := DFunLike.congr_fun (h w hw) y
    have hp := DFunLike.congr_fun (coverProjection_mul_initial (C := C) hw) y
    change T ((star w * w) y) - p ((star w * w) y) = 0
    exact sub_eq_zero.mpr (hT.trans hp.symm)
  ext x
  have hx : p x ∈ spanClosure (coverGenerators C) :=
    coverProjection_range C ▸ (show p x ∈ p.range from ⟨x, rfl⟩)
  have hTx := DFunLike.congr_fun hs x
  have hpx := DFunLike.congr_fun (coverProjection_projection C).isIdempotentElem.eq x
  have hz : T (p x) = p (p x) := sub_eq_zero.mp (hk hx)
  exact hTx.symm.trans (hz.trans hpx)

/-- An operator annihilating every generating support annihilates its
actual closed sum, with no separability premise. -/
theorem annihilates_cover (C : Set Op) (T : Op)
    (h : ∀ w ∈ C, T * (star w * w) = 0) : T * coverProjection C = 0 := by
  let p := coverProjection C
  have hk : spanClosure (coverGenerators C) ≤ T.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker
    apply Submodule.span_le.mpr
    rintro x ⟨w, hw, y, rfl⟩
    exact DFunLike.congr_fun (h w hw) y
  ext x
  have hx : p x ∈ spanClosure (coverGenerators C) :=
    coverProjection_range C ▸ (show p x ∈ p.range from ⟨x, rfl⟩)
  exact hk hx

/-- The closed-sum projection depends only on the initial projections
of the family, even when these repeats are not injectively labeled. -/
theorem cover_range_congr {I : Type*} {v w : I → Op}
    (h : ∀ i, star (v i) * v i = star (w i) * w i) :
    coverProjection (Set.range v) = coverProjection (Set.range w) := by
  have he : coverGenerators (Set.range v) = coverGenerators (Set.range w) := by
    ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, y, rfl⟩
      exact ⟨w i, Set.mem_range_self i, y, DFunLike.congr_fun (h i).symm y⟩
    · rintro ⟨_, ⟨i, rfl⟩, y, rfl⟩
      exact ⟨v i, Set.mem_range_self i, y, DFunLike.congr_fun (h i) y⟩
  let proj (G : Set H) : Op :=
    letI : CompleteSpace (spanClosure G) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    (spanClosure G).starProjection
  exact congrArg proj he

/-- The initial/final support projections themselves, within the same
representation, regardless of the cardinality of the family. -/
theorem exists_orthogonal_sum (M : VonNeumannAlgebra H) (C : Set Op) (hm : C ⊆ M)
    (hp : ∀ w ∈ C, w * star w * w = w)
    (hi : C.Pairwise fun v w => (star v * v) * (star w * w) = 0)
    (hf : C.Pairwise fun v w => (v * star v) * (w * star w) = 0) :
    ∃ V ∈ M, star V * V = coverProjection C ∧ V * star V = coverProjection (star '' C) := by
  classical
  let s (F : Finset C) : Op := ∑ i ∈ F, i.val
  have hi₀ (v w : C) (hn : v ≠ w) : v.val * star w.val = 0 := by
    have he := hi v.property w.property (fun h => hn (Subtype.ext h))
    have hv : v.val * (star v.val * v.val) = v.val := cube_right (hp v.val v.property)
    have hw : star w.val * w.val * star w.val = star w.val := cube_star (hp w.val w.property)
    calc
      _ = (v.val * (star v.val * v.val)) * ((star w.val * w.val) * star w.val) := by rw [hv, hw]
      _ = v.val * ((star v.val * v.val) * (star w.val * w.val)) * star w.val := by
        simp only [mul_assoc]
      _ = 0 := by rw [he, mul_zero, zero_mul]
  have hf₀ (v w : C) (hn : v ≠ w) : star v.val * w.val = 0 :=
    orthogonal_final_star_mul (hp _ v.property) (hp _ w.property)
      (hf v.property w.property (fun h => hn (Subtype.ext h)))
  have hgram (F : Finset C) : star (s F) * s F = finiteSupport C F := by
    simp only [s, finiteSupport, star_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hiF
    exact Finset.sum_eq_single_of_mem i hiF (fun k _ hk => hf₀ k i hk)
  have hsMem (F : Finset C) : s F ∈ M := by
    exact sum_mem (fun i _ => hm i.property)
  have hsBound (F : Finset C) : ‖s F‖ ≤ 1 := by
    have h := (finiteSupport_projection hp hi F).norm_le
    rw [← hgram, CStarRing.norm_star_mul_self] at h
    nlinarith [norm_nonneg (s F)]
  let u : Ultrafilter (Finset C) := Ultrafilter.of atTop
  let f (F : Finset C) : WOp := ContinuousLinearMapWOT.ofCLM (s F)
  have hmem : {T : WOp | T.toCLM ∈ M ∧ ‖T.toCLM - (0 : WOp).toCLM‖ ≤ 1} ∈
      Ultrafilter.map f u := by
    apply Ultrafilter.mem_map.mpr
    exact Filter.Eventually.of_forall (fun F => ⟨hsMem F, by simpa using hsBound F⟩)
  obtain ⟨v, hv, hlim⟩ := IsCompact.ultrafilter_le_nhds'
    (ExpectationGapWOT.isCompact_vonNeumann_ball M (0 : WOp) 1) (Ultrafilter.map f u) hmem
  let V : Op := v.toCLM
  change Tendsto f (u : Filter (Finset C)) (𝓝 v) at hlim
  have hright {a b : Op} (h : ∀ᶠ F in (u : Filter (Finset C)), s F * a = b) : V * a = b := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hlim.mul_const (ContinuousLinearMapWOT.ofCLM a))
    exact tendsto_const_nhds.congr' (h.mono fun F hF => congrArg ContinuousLinearMapWOT.ofCLM hF.symm)
  have hleft {a b : Op} (h : ∀ᶠ F in (u : Filter (Finset C)), a * s F = b) : a * V = b := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hlim.const_mul (ContinuousLinearMapWOT.ofCLM a))
    exact tendsto_const_nhds.congr' (h.mono fun F hF => congrArg ContinuousLinearMapWOT.ofCLM hF.symm)
  let p := coverProjection C
  let q := coverProjection (star '' C)
  have hpw (w : C) : p * (star w.val * w.val) = star w.val * w.val := coverProjection_mul_initial w.property
  have hqw (w : C) : q * (w.val * star w.val) = w.val * star w.val := by
    simpa only [star_star] using coverProjection_mul_initial (C := star '' C)
      (show star w.val ∈ star '' C from ⟨w.val, w.property, rfl⟩)
  have hws (w : C) : w.val * p = w.val := by
    have h := congrArg star (hpw w)
    have hpstar : star p = p := (coverProjection_projection C).isSelfAdjoint.star_eq
    simp only [star_mul, star_star, hpstar] at h
    calc
      w.val * p = (w.val * (star w.val * w.val)) * p := by rw [cube_right (hp _ w.property)]
      _ = w.val := by rw [mul_assoc, h, cube_right (hp _ w.property)]
  have hsw (w : C) : q * w.val = w.val := by
    calc
      q * w.val = q * ((w.val * star w.val) * w.val) := by rw [hp _ w.property]
      _ = w.val := by rw [← mul_assoc, hqw, hp _ w.property]
  have hVp : V * p = V := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hlim.mul_const (ContinuousLinearMapWOT.ofCLM p))
    apply hlim.congr'
    exact .of_forall (fun F => congrArg ContinuousLinearMapWOT.ofCLM
      (show s F = s F * p by simp only [s, Finset.sum_mul, hws]))
  have hqV : q * V = V := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hlim.const_mul (ContinuousLinearMapWOT.ofCLM q))
    apply hlim.congr'
    exact .of_forall (fun F => congrArg ContinuousLinearMapWOT.ofCLM
      (show s F = q * s F by simp only [s, Finset.mul_sum, hsw]))
  have hlarge (w : C) : ∀ᶠ F in (u : Filter (Finset C)), w ∈ F := by
    have hh : ∀ᶠ F in (u : Filter (Finset C)), ({w} : Finset C) ≤ F :=
      Ultrafilter.of_le atTop (eventually_ge_atTop _)
    exact hh.mono (fun F hF => Finset.singleton_subset_iff.mp hF)
  have hVw (w : C) : V * (star w.val * w.val) = w.val := by
    apply hright
    filter_upwards [hlarge w] with F hF
    simp only [s, Finset.sum_mul]
    rw [Finset.sum_eq_single_of_mem w hF, cube_right (hp _ w.property)]
    intro k _ hk
    rw [← mul_assoc, hi₀ k w hk, zero_mul]
  have hwV (w : C) : star w.val * V = star w.val * w.val := by
    apply hleft
    filter_upwards [hlarge w] with F hF
    simp only [s, Finset.mul_sum]
    exact Finset.sum_eq_single_of_mem w hF (fun k _ hk => hf₀ w k (Ne.symm hk))
  have hW (w : C) : (w.val * star w.val) * V = w.val := by
    apply hleft
    filter_upwards [hlarge w] with F hF
    simp only [s, Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem w hF, hp _ w.property]
    intro k _ hk
    rw [mul_assoc, hf₀ w k hk.symm, mul_zero]
  have hU (w : C) : V * star w.val = w.val * star w.val := by
    apply hright
    filter_upwards [hlarge w] with F hF
    simp only [s, Finset.sum_mul]
    exact Finset.sum_eq_single_of_mem w hF (fun k _ hk => hi₀ k w hk)
  refine ⟨V, hv.1, ?_, ?_⟩
  · apply eq_cover_of_fixed C (star V * V) (by rw [mul_assoc, hVp])
    intro w hw
    rw [mul_assoc, hVw ⟨w, hw⟩]
    simpa only [star_mul, star_star] using congrArg star (hwV ⟨w, hw⟩)
  · have hq' : star V * q = star V := by
      have hqs : star q = q := (coverProjection_projection (star '' C)).isSelfAdjoint.star_eq
      simpa only [star_mul, hqs] using congrArg star hqV
    apply eq_cover_of_fixed (star '' C) (V * star V) (by rw [mul_assoc, hq'])
    rintro _ ⟨w, hw, rfl⟩
    simp only [star_star]
    have hstar' : star V * (w * star w) = star w := by
      simpa only [star_mul, star_star] using congrArg star (hW ⟨w, hw⟩)
    rw [mul_assoc, hstar']
    exact hU ⟨w, hw⟩

end ExpectationGap.OrthogonalPartialIsometrySum
