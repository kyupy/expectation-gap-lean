import InfiniteProjectionCorner

/-! Concrete maximal matching between two projections, with no type or
trace hypothesis. Their unmatched parts have orthogonal central supports. -/

noncomputable section
open ContinuousLinearMap Set
open scoped Classical

namespace ExpectationGap.FiniteProjectionMatching
open CentralSupport OrthogonalPartialIsometrySum InfiniteProjectionCorner
set_option maxHeartbeats 750000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem flip_proj {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p * q = q) : q * p = q := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h

private theorem support_orth {a b s p : Op} (hs : IsStarProjection s)
    (hps : p * s = s) (har : a * (p - s) = a) (hsb : s * (star b * b) = star b * b) :
    (star a * a) * (star b * b) = 0 := by
  have hds : (p - s) * s = 0 := by rw [sub_mul, hps, hs.isIdempotentElem.eq, sub_self]
  have hz : (p - s) * (star b * b) = 0 := by
    calc
      _ = (p - s) * (s * (star b * b)) := congrArg ((p - s) * ·) hsb.symm
      _ = 0 := by rw [← mul_assoc, hds, zero_mul]
  calc
    _ = star a * ((a * (p - s)) * (star b * b)) := by rw [har, mul_assoc]
    _ = 0 := by rw [mul_assoc a, hz, mul_zero, mul_zero]

/-- A partial isometry between the maximal matchable pieces of p and q.
The source residual annihilates the central carrier of the target residual. -/
theorem exists_maximal_matching (M : VonNeumannAlgebra H) {p q : Op}
    (hpM : p ∈ M) (hqM : q ∈ M) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ∃ v ∈ M, ∃ s ∈ M, ∃ t ∈ M, IsStarProjection s ∧ IsStarProjection t ∧
      star v * v = s ∧ v * star v = t ∧ p * s = s ∧ q * t = t ∧
      (p - s) * carrier M (q - t) = 0 := by
  classical
  let A : Set Op := {w | w ∈ M ∧ w ≠ 0 ∧ w * star w * w = w ∧ w * p = w ∧ q * w = w}
  let R (w u : Op) : Prop := (star w * w) * (star u * u) = 0 ∧ (w * star w) * (u * star u) = 0
  obtain ⟨C,hC,horth,hmax⟩ := exists_maximal_pairwise A R
  let s := coverProjection C
  let t := coverProjection (star '' C)
  have hs : IsStarProjection s := coverProjection_projection C
  have ht : IsStarProjection t := coverProjection_projection _
  have hsM : s ∈ M := coverProjection_mem M fun _ hw => (hC hw).1
  have htM : t ∈ M := coverProjection_mem M (by rintro _ ⟨w,hw,rfl⟩; exact star_mem (hC hw).1)
  have hps : p * s = s := carrier_mul_coverProjection hp (fun w hw => (hC hw).2.2.2.1)
  have hqt : q * t = t := by
    apply carrier_mul_coverProjection hq
    rintro _ ⟨w, hw, rfl⟩
    simpa only [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star (hC hw).2.2.2.2
  obtain ⟨v,hvM,hvs,hvt⟩ := exists_orthogonal_sum M C (fun _ hw => (hC hw).1)
    (fun w hw => (hC hw).2.2.1) (fun _ hx _ hy hxy => (horth hx hy hxy).1)
    (fun _ hx _ hy hxy => (horth hx hy hxy).2)
  refine ⟨v,hvM,s,hsM,t,htM,hs,ht,hvs,hvt,hps,hqt,?_⟩
  by_contra hn
  have hP := hs.sub_of_mul_eq_left hp (flip_proj hp hs hps)
  have hQ := ht.sub_of_mul_eq_left hq (flip_proj hq ht hqt)
  obtain ⟨w, hwM, hw0, hwcube, hQw, hwP⟩ :=
    cornerWitness M (sub_mem hqM htM) hQ _ (sub_mem hpM hsM) hP
      (exists_nonzero_corner M hQ.isSelfAdjoint hP.isSelfAdjoint hn)
  have hwA : w ∈ A := by
    refine ⟨hwM,hw0,hwcube,?_,?_⟩
    · calc
        w * p = (w * (p-s)) * p := congrArg (· * p) hwP.symm
        _ = w := by rw [mul_assoc, sub_mul, hp.isIdempotentElem.eq, flip_proj hp hs hps, hwP]
    · calc
        q * w = q * ((q-t) * w) := congrArg (q * ·) hQw.symm
        _ = w := by rw [← mul_assoc, mul_sub, hq.isIdempotentElem.eq, hqt, hQw]
  have hall (u : Op) (hu : u ∈ C) : R w u := by
    refine ⟨support_orth hs hps hwP (coverProjection_mul_initial hu),?_⟩
    have hQw' : star w * (q-t) = star w := by
      simpa only [star_mul, hQ.isSelfAdjoint.star_eq] using congrArg star hQw
    have hh := support_orth (a := star w) (b := star u) ht hqt hQw'
      (coverProjection_mul_initial (C := star '' C) (show star u ∈ star '' C from ⟨u,hu,rfl⟩))
    simpa only [star_star] using hh
  have hwC : w ∈ C := by
    apply hmax _ hwA
    intro u hu _
    obtain ⟨h1,h2⟩ := hall u hu
    exact ⟨⟨h1,h2⟩,⟨by simpa only [star_mul,star_star,star_zero] using congrArg star h1,
      by simpa only [star_mul,star_star,star_zero] using congrArg star h2⟩⟩
  have hww := (hall w hwC).1
  have he : (star w * w) * (star w * w) = star w * w := by
    calc
      _ = star w * ((w * star w) * w) := by simp only [mul_assoc]
      _ = _ := by rw [hwcube]
  exact hw0 (star_mul_self_eq_zero.mp (he.symm.trans hww))

end ExpectationGap.FiniteProjectionMatching
#print axioms ExpectationGap.FiniteProjectionMatching.exists_maximal_matching
