import YeadonProjectionNull
import ConcretePredualWeakTopology
import ConcretePredualConjugation
import NormalAveragingScalarWindow
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! For arbitrary directed tests of decreasing projections, the full unitary
orbit of a normal functional is uniformly small. A single sequence of
disjoint difference windows suffices, without a countable cofinal set. -/

noncomputable section
open Set Filter Topology
open scoped Classical InnerProductSpace ComplexOrder
namespace ExpectationGap.YeadonUniformProjectionDecay
open ConcretePredualWeakTopology ConcretePredualConjugation UnitaryDualAction
open ConcreteVectorState InfiniteProjectionCorner NormalAveragingWindow
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 70000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem conjugates_null (M : VonNeumannAlgebra H) (hf : IsFinite M 1)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) (hn : f ∈ predual M)
    (p : ℕ → M.toStarSubalgebra) (hp : ∀ n, IsStarProjection (p n))
    (ho : ∀ i j, i ≠ j → p i * p j = 0) (u : ℕ → unitary M.toStarSubalgebra) :
    Tendsto (fun n => dualAction (u n) f (p n)) atTop (𝓝 0) := by
  let v (n : ℕ) := star (u n).val * p n
  let q (n : ℕ) := star (u n).val * p n * (u n).val
  have hi (n : ℕ) : star (v n) * v n = p n := by
    simp only [v,star_mul,star_star,(hp n).isSelfAdjoint.star_eq,mul_assoc,
      ← mul_assoc (u n).val (star (u n).val), Unitary.mul_star_self_of_mem (u n).property,
      one_mul,(hp n).isIdempotentElem.eq]
  have hq (n : ℕ) : v n * star (v n) = q n := by
    simp only [v,q,star_mul,star_star,(hp n).isSelfAdjoint.star_eq,mul_assoc,
      ← mul_assoc (p n) (p n),(hp n).isIdempotentElem.eq]
  have hlim := YeadonProjectionNull.tendsto_zero_of_orthogonal_equiv M hf
    (fun n => (p n).val) (fun n => (q n).val) (fun n => (v n).val)
    (fun n => (hp n).map M.toStarSubalgebra.subtype) (fun n => (v n).property)
    (fun n => congrArg Subtype.val (hi n)) (fun n => congrArg Subtype.val (hq n))
    (fun i j hij => congrArg Subtype.val (ho i j hij))
  have hw : Tendsto (fun n => normToWOT M (q n)) atTop (𝓝 (normToWOT M 0)) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact Filter.Tendsto.inner tendsto_const_nhds (hlim x)
  have hw' := DecreasingEffects.tendsto_ultraweak_of_wot_of_bounded M (r := 1) hw
    (Eventually.of_forall fun n => by
      change ‖q n‖ ≤ 1
      change ‖star (u n).val * p n * (u n).val‖ ≤ 1
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (u n).property)]
      exact (hp n).norm_le)
  have hc := (mem_predual_iff M f).mp hn
  have hh := (@Continuous.tendsto _ _ (ultraweakTopology M) _ _ hc (normToWOT M 0)).comp hw'
  change Tendsto (fun n => f (q n)) atTop (𝓝 (f 0)) at hh
  simpa only [dualAction_apply,q,map_zero] using hh

/-- Uniformity in the entire unitary group. The filter is arbitrary
provided that it tends up the ordering; no NeBot hypothesis is required. -/
theorem eventually_uniform {ι : Type*} [Preorder ι] {l : Filter ι}
    (htail : ∀ i, ∀ᶠ j in l, i ≤ j) (M : VonNeumannAlgebra H) (hf : IsFinite M 1)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) (hn : f ∈ predual M)
    (p : ι → M.toStarSubalgebra) (hp : ∀ i, IsStarProjection (p i))
    (ha : Antitone p) (hlb : IsGLB (range p) 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ u : unitary M.toStarSubalgebra, ‖dualAction u f (p i)‖ < ε := by
  let g (u : unitary M.toStarSubalgebra) (i : ι) := dualAction u f (p i)
  have hz (u : unitary M.toStarSubalgebra) : Tendsto (g u) l (𝓝 0) := by
    have hu := (mem_predual_iff M _).mp (preserves_predual M u f hn)
    have hi := DecreasingEffects.tendsto_ultraweak_zero_of_isGLB M p
      (.of_forall fun i => sub_nonneg.mp (hp i).one_sub.nonneg)
      (fun i => (htail i).mono fun _ hij => ha hij) hlb
    have hh := (@Continuous.tendsto _ _ (ultraweakTopology M) _ _ hu (normToWOT M 0)).comp hi
    change Tendsto (g u) l (𝓝 (dualAction u f 0)) at hh
    simpa only [map_zero] using hh
  by_contra hbad
  obtain ⟨k,u,hk,-,-,hd⟩ := select_windows htail g hz hε hbad
  let P (n : ℕ) := p (k n)
  let d (n : ℕ) := P n - P (n+1)
  have hP (n : ℕ) : IsStarProjection (P n) := hp _
  have hPa : Antitone P := ha.comp_monotone hk
  have hmul (i j : ℕ) (h : i ≤ j) : P i*P j=P j := ((hP i).mul_right_and_mul_left_of_nonneg_of_le (hP j).nonneg (hPa h)).2
  have hdP (n : ℕ) : IsStarProjection (d n) :=
    (hP _).sub_of_mul_eq_right (hP _) (hmul n (n+1) (Nat.le_succ n))
  have horth (i j : ℕ) (h : i < j) : d i*d j=0 := by
    simp only [d,sub_mul,mul_sub,hmul i j h.le,hmul (i+1) j h,hmul i (j+1) (by omega),
      hmul (i+1) (j+1) (by omega),sub_self]
  have hor (i j : ℕ) (h : i ≠ j) : d i*d j=0 := by
    rcases lt_or_gt_of_ne h with h|h
    · exact horth i j h
    · simpa only [star_mul,star_zero,(hdP i).isSelfAdjoint.star_eq,(hdP j).isSelfAdjoint.star_eq]
        using congrArg star (horth j i h)
  have hl := conjugates_null M hf f hn d hdP hor u
  obtain ⟨n,hh⟩ := (hl.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using half_pos hε))).exists
  apply (not_lt_of_ge (hd n))
  simpa only [g,d,P,map_sub] using hh

end ExpectationGap.YeadonUniformProjectionDecay
#print axioms ExpectationGap.YeadonUniformProjectionDecay.eventually_uniform
