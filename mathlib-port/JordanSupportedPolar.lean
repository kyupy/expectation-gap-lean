import NormalPositiveSupport
import ConcreteNormalJordan
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-! The genuine support polar partial symmetry, rather than a maximizing Jordan cut.
The modulus is the positive-plus-negative sum, retaining its original mass. -/
open Set
set_option maxHeartbeats 850000
open scoped ComplexOrder CStarAlgebra
namespace ExpectationGap.JordanSupportedPolar
noncomputable section
open Candidate2ConcreteNormalJordan ExpectationGapCompression
attribute [local instance] ExpectationGap.ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H)

/-- The off-support unitization 2q−1 has the correct functional, but the
partial sign carried by supp(|f|) is the one uniquely visible to |f|. -/
theorem exists_supported_polar (f : N.toStarSubalgebra →L[ℂ] ℂ) (hf : f ≠ 0)
    (hHerm : ∀ x, f (star x) = star (f x)) (hn : IsUltraweak N f) :
    ∃ (p m : N.toStarSubalgebra →P[ℂ] ℂ) (e s : N.toStarSubalgebra)
      (he : IsStarProjection e),
      IsUltraweak N p ∧ IsUltraweak N m ∧
      (∀ x, f x = p x - m x) ∧ (p 1).re + (m 1).re = ‖f‖ ∧
      e ≠ 0 ∧ (p+m) (1-e) = 0 ∧ IsSelfAdjoint s ∧ e*s=s ∧ s*s=e ∧
      (∀ x, f x = (p+m) (s*x)) ∧ (∀ x, (p+m) (s*x) = (p+m) (x*s)) ∧
      (∀ x, (p+m) (star x*x) = 0 ↔ x*e=0) ∧
      (∀ x, 0 ≤ x → e*x*e=x → (p+m) x=0 → x=0) ∧
      (∀ x : (Candidate2AlgebraCorner.corner N e he).toStarSubalgebra,
        Candidate2FinitePullback.restrictCorner N e he (p+m).toPositiveLinearMap (star x*x)=0 → x=0) := by
  obtain ⟨p,m,q,hsplit,hmass,-,hpn,hmn,hq,hpq,hmq⟩ := exists_ultraweak_jordan_projection N f hHerm hn
  let ρ := (p+m).toPositiveLinearMap
  let u := q-(1-q)
  have hu : IsSelfAdjoint u := by change star (q-(1-q)) = _; rw [star_sub,star_sub,star_one,hq.isSelfAdjoint.star_eq]
  have hq2 := hq.isIdempotentElem.eq
  have hu2 : u*u=1 := by
    dsimp only [u]
    noncomm_ring [hq2]
  have hpq' := null_effect_mul p.toPositiveLinearMap (sub_nonneg.mpr hq.le_one)
    (sub_le_self 1 hq.nonneg) hpq
  have hmq' := null_effect_mul m.toPositiveLinearMap hq.nonneg hq.le_one hmq
  change (∀ x, p ((1-q)*x)=0) ∧ ∀ x, p (x*(1-q))=0 at hpq'
  change (∀ x, m (q*x)=0) ∧ ∀ x, m (x*q)=0 at hmq'
  have hpL (x) : p (q*x) = p x := by
    have h := hpq'.1 x
    change p ((1-q)*x)=0 at h
    rw [sub_mul,one_mul,map_sub,sub_eq_zero] at h
    exact h.symm
  have hpR (x) : p (x*q) = p x := by
    have h := hpq'.2 x
    change p (x*(1-q))=0 at h
    rw [mul_sub,mul_one,map_sub,sub_eq_zero] at h
    exact h.symm
  have hAbsL (x) : ρ (u*x)=f x := by
    change p ((q-(1-q))*x) + m ((q-(1-q))*x) = _
    rw [sub_mul,map_sub,map_sub, hpL, hpq'.1, hmq'.1, sub_zero, zero_sub, hsplit]
    rw [sub_mul,one_mul,map_sub,hmq'.1,sub_zero, sub_eq_add_neg]
  have hAbsR (x) : ρ (x*u)=f x := by
    change p (x*(q-(1-q))) + m (x*(q-(1-q))) = _
    rw [mul_sub,map_sub,map_sub, hpR, hpq'.2, hmq'.2, sub_zero, zero_sub, hsplit]
    rw [mul_sub,mul_one,map_sub,hmq'.2,sub_zero,sub_eq_add_neg]
  have hc (x) : ρ (u*x)=ρ (x*u) := (hAbsL x).trans (hAbsR x).symm
  have hρn : IsUltraweak N ρ := by
    let _ : TopologicalSpace (ConcreteVectorState.WOTCarrier N) := ConcreteVectorState.ultraweakTopology N
    exact hpn.add hmn
  have hmass' : 0 < (ρ 1).re := by
    change 0 < (p 1 + m 1).re
    rw [Complex.add_re, hmass]; exact norm_pos_iff.mpr hf
  obtain ⟨e,he,he0,hnull,hEquiv,hfCorner⟩ :=
    NormalCoefficientSupport.exists_positive_support N ρ hρn hmass'
  let v := 1-e
  have hv : IsStarProjection v := he.one_sub
  have hkill := null_effect_mul ρ hv.nonneg hv.le_one hnull
  have heL (x) : ρ (e*x)=ρ x := by
    have h := hkill.1 x
    change ρ ((1-e)*x)=0 at h
    rw [sub_mul,one_mul,map_sub,sub_eq_zero] at h
    exact h.symm
  have heR (x) : ρ (x*e)=ρ x := by
    have h := hkill.2 x
    change ρ (x*(1-e))=0 at h
    rw [mul_sub,mul_one,map_sub,sub_eq_zero] at h
    exact h.symm
  have htest : ρ (star (v*u) * (v*u)) = 0 := by
    rw [star_mul,hu.star_eq,hv.isSelfAdjoint.star_eq,mul_assoc,← mul_assoc v v,
      hv.isIdempotentElem.eq,hc,mul_assoc,hu2,mul_one]
    exact hnull
  have hcross := (hEquiv (v*u)).1 htest
  change ((1-e)*u)*e=0 at hcross
  rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at hcross
  have hreverse := congrArg star hcross
  simp only [star_mul,hu.star_eq,he.isSelfAdjoint.star_eq] at hreverse
  have hEU : e*u=u*e := hreverse.trans ((mul_assoc e u e).symm.trans hcross.symm)
  let s := e*u
  have hs : IsSelfAdjoint s := by
    change star (e*u)=e*u
    rw [star_mul,hu.star_eq,he.isSelfAdjoint.star_eq,hEU]
  have hse : e*s=s := by change e*(e*u)=e*u; rw [← mul_assoc,he.isIdempotentElem.eq]
  have hs2 : s*s=e := by
    change (e*u)*(e*u)=e
    rw [mul_assoc, ← mul_assoc u e, ← hEU, mul_assoc e u, hu2, mul_one, he.isIdempotentElem.eq]
  have hpol (x) : f x=ρ (s*x) := by change f x=ρ ((e*u)*x); rw [mul_assoc,heL,hAbsL]
  have hpc (x) : ρ (s*x)=ρ (x*s) := by
    rw [← hpol]
    change f x=ρ (x*(e*u))
    rw [hEU,← mul_assoc,heR,hAbsR]
  refine ⟨p,m,e,s,he,hpn,hmn,hsplit,hmass,he0,hnull,hs,hse,hs2,hpol,hpc,hEquiv,?_,hfCorner⟩
  intro x hx hxe hρx
  let y := CFC.sqrt x
  have hy : star y*y=x := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq, CFC.sqrt_mul_sqrt_self x hx]
  have hye : y*e=0 := (hEquiv y).1 (hy ▸ hρx)
  have hxe0 : x*e=0 := by rw [← hy, mul_assoc, hye, mul_zero]
  rw [← hxe, mul_assoc, hxe0, mul_zero]
end
end ExpectationGap.JordanSupportedPolar
#print axioms ExpectationGap.JordanSupportedPolar.exists_supported_polar
