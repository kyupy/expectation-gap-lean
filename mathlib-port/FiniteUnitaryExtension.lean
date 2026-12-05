import FiniteProjectionMatching
import ProjectionCornerCases

/-! Any partial isometry inside a finite represented projection extends,
with its original values unchanged, to a unitary in the same corner. -/

noncomputable section
open ContinuousLinearMap Set
open scoped Classical
namespace ExpectationGap.FiniteUnitaryExtension
open CentralSupport InfiniteProjectionCorner ProjectionCornerCases FiniteProjectionMatching
set_option maxHeartbeats 750000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem flip {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p * q = q) : q * p = q := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h

private theorem left_of_final {v q : Op} (hq : IsStarProjection q) (hv : v * star v = q) :
    q * v = v := by
  have h := mul_initial_eq_self (u := star v) hq (by simpa only [star_star] using hv)
  simpa only [star_mul, star_star, hq.isSelfAdjoint.star_eq] using congrArg star h

omit [CompleteSpace H] in
private theorem chain {r p v : Op} (hrp : r * p = p) (hpv : p * v = v) : r * v = v := by
  calc
    _ = r * (p * v) := congrArg (r * ·) hpv.symm
    _ = v := by rw [← mul_assoc, hrp, hpv]

private theorem perp_of_sub {r p s : Op} (hp : IsStarProjection p)
    (hpr : p * r = p) (h : (r-p)*s=s) : p*s=0 := by
  calc
    _ = p * ((r-p)*s) := congrArg (p * ·) h.symm
    _ = 0 := by rw [← mul_assoc, mul_sub, hpr, hp.isIdempotentElem.eq, sub_self, zero_mul]

private theorem below_of_diff {r p s : Op} (hr : IsStarProjection r)
    (hrp : r * p = p) (h : (r-p)*s = s) : r*s=s := chain (by rw [mul_sub, hr.isIdempotentElem.eq, hrp]) h

omit [CompleteSpace H] in
private theorem cross {a b p q : Op} (ha : a * p = a) (hb : q * b = b)
    (hpq : p*q=0) : a*b=0 := by
  calc
    _ = (a*p)*(q*b) := by rw [ha,hb]
    _ = a*(p*q)*b := by simp only [mul_assoc]
    _ = 0 := by rw [hpq, mul_zero, zero_mul]

/-- A maximal match in a finite corner cannot have any source or target
residual. The argument cuts to the central carrier of the target residual. -/
theorem residual_eq_zero (M : VonNeumannAlgebra H) {r v s t : Op} (hrM : r ∈ M)
    (hvM : v ∈ M) (hr : IsStarProjection r) (hs : IsStarProjection s) (ht : IsStarProjection t)
    (hf : IsFinite M r) (hi : star v * v = s) (ho : v * star v = t)
    (hrs : r * s = s) (hrt : r * t = t) (h : (r-s)*carrier M (r-t)=0) : s=r ∧ t=r := by
  let z := carrier M (r-t)
  have htM : t ∈ M := ho ▸ mul_mem hvM (star_mem hvM)
  have hsM : s ∈ M := hi ▸ mul_mem (star_mem hvM) hvM
  have hz : IsStarProjection z := carrier_projection M (r-t)
  have hzm := carrier_mem_central M (sub_mem hrM htM)
  have comm (a : Op) (ha : a ∈ M) : a * z = z * a :=
    VonNeumannAlgebra.mem_commutant_iff.mp hzm.2 a ha
  have hzr : IsStarProjection (r*z) := hr.mul hz (comm r hrM)
  have hf' : IsFinite M (r*z) := finite_of_subprojection M hrM (mul_mem hrM hzm.1) hr hzr
    (by rw [← mul_assoc, hr.isIdempotentElem.eq]) hf
  have hs0 : r*z=s*z := by
    apply sub_eq_zero.mp
    rw [← sub_mul]
    exact h
  have hsq (a : Op) (ham : a ∈ M) : z*a*z=a*z := by
    rw [← comm a ham, mul_assoc, hz.isIdempotentElem.eq]
  have hh : star (v*z) * (v*z) = r*z := by
    rw [star_mul, hz.isSelfAdjoint.star_eq]
    calc
      _ = z * (star v * v) * z := by simp only [mul_assoc]
      _ = _ := by rw [hi,hsq s hsM,hs0]
  have hrv : r*v=v := chain hrt (left_of_final ht ho)
  have hh' : (r*z)*(v*z)=v*z := by
    calc
      _ = r * (z*v*z) := by simp only [mul_assoc]
      _ = _ := by rw [hsq v hvM, ← mul_assoc, hrv]
  have hct := hf' _ (mul_mem hvM hzm.1) hh hh'
  have hzv : v*z*(star (v*z))=t*z := by
    rw [star_mul,hz.isSelfAdjoint.star_eq]
    calc
      _ = v*(z*z)*star v := by simp only [mul_assoc]
      _ = _ := by rw [hz.isIdempotentElem.eq, mul_assoc, ← comm (star v) (star_mem hvM), ← mul_assoc, ho]
  have hneg : (r-t)*z=0 := by rw [sub_mul, ← hct, hzv, sub_self]
  have hfix : (r-t)*z=r-t := (comm (r-t) (sub_mem hrM htM)).trans (carrier_mul_self M (r-t))
  have htr : t=r := (sub_eq_zero.mp (hfix.symm.trans hneg)).symm
  have hi' : star (star v)*star v=r := by rw [star_star, ho, htr]
  have hvr : v*r=v := by
    calc
      _ = (v*s)*r := congrArg (· *r) (mul_initial_eq_self hs hi).symm
      _ = _ := by rw [mul_assoc,flip hr hs hrs,mul_initial_eq_self hs hi]
  have hrv' : r*star v=star v := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq] using congrArg star hvr
  have hh'' := hf _ (star_mem hvM) hi' hrv'
  exact ⟨hi.symm.trans (by simpa only [star_star] using hh''), htr⟩

/-- Finite corner unitary extension. The equality U*p=v retains the
specified partial isometry itself, so iterative extensions are coherent. -/
theorem exists_unitary_extension (M : VonNeumannAlgebra H) {r v p q : Op}
    (hrM : r ∈ M) (hvM : v ∈ M) (hr : IsStarProjection r) (hf : IsFinite M r)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hi : star v * v = p) (ho : v * star v = q) (hrp : r*p=p) (hrq : r*q=q) :
    ∃ U ∈ M, star U*U=r ∧ U*star U=r ∧ U*p=v := by
  have hpM : p ∈ M := hi ▸ mul_mem (star_mem hvM) hvM
  have hqM : q ∈ M := ho ▸ mul_mem hvM (star_mem hvM)
  obtain ⟨w,hwM,s,hsM,t,htM,hs,ht,hsi,hto,hps,hqt,hres⟩ :=
    exists_maximal_matching M (sub_mem hrM hpM) (sub_mem hrM hqM)
      (hp.sub_of_mul_eq_right hr hrp) (hq.sub_of_mul_eq_right hr hrq)
  have h0 : p*s=0 := perp_of_sub hp (flip hr hp hrp) hps
  have h1 : q*t=0 := perp_of_sub hq (flip hr hq hrq) hqt
  have hsp : s*p=0 := by simpa only [star_mul, hp.isSelfAdjoint.star_eq,
    hs.isSelfAdjoint.star_eq, star_zero] using congrArg star h0
  have hvp := mul_initial_eq_self hp hi
  have hws := mul_initial_eq_self hs hsi
  have hqv := left_of_final hq ho
  have htw := left_of_final ht hto
  have hvsq : star v * q = star v := by
    simpa only [star_mul,hq.isSelfAdjoint.star_eq] using congrArg star hqv
  have hsws : s*star w=star w := by
    simpa only [star_mul,hs.isSelfAdjoint.star_eq] using congrArg star hws
  have hx : star v*w=0 := cross hvsq htw h1
  have hy : v*star w=0 := cross hvp hsws h0
  have hx' : star w*v=0 := by simpa only [star_mul,star_zero,star_star] using congrArg star hx
  have hy' : w*star v=0 := by simpa only [star_mul,star_zero,star_star] using congrArg star hy
  have H1 : star (v+w)*(v+w)=p+s := by
    simp only [star_add,add_mul,mul_add,hx,hx',hi,hsi,add_zero,zero_add]
  have H2 : (v+w)*star (v+w)=q+t := by
    simp only [star_add,add_mul,mul_add,hy,hy',ho,hto,add_zero,zero_add]
  obtain ⟨hS,hT⟩ := residual_eq_zero M hrM (add_mem hvM hwM) hr (hp.add hs h0)
    (hq.add ht h1) hf H1 H2 (by rw [mul_add,hrp,below_of_diff hr hrp hps])
    (by rw [mul_add,hrq,below_of_diff hr hrq hqt]) (by simpa only [← sub_add_eq_sub_sub] using hres)
  refine ⟨v+w,add_mem hvM hwM,H1.trans hS,H2.trans hT,?_⟩
  have hwp : w*p=0 := by
    calc
      _ = (w*s)*p := congrArg (· *p) hws.symm
      _ = _ := by rw [mul_assoc,hsp,mul_zero]
  rw [add_mul,hvp,hwp,add_zero]

end ExpectationGap.FiniteUnitaryExtension
#print axioms ExpectationGap.FiniteUnitaryExtension.exists_unitary_extension
