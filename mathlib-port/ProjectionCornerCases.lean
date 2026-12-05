import InfiniteProjectionCorner
import SigmaFiniteProjectionCorner

/-! Local type alternatives sufficient for an expectation argument:
an arbitrary nonzero projection contains either a properly infinite
corner or a finite corner with a faithful normal state. Finiteness of
the latter is geometric; a faithful normal trace remains additional
input for the tracial analytic branch. -/

noncomputable section
open ContinuousLinearMap
open scoped Classical

namespace ExpectationGap.ProjectionCornerCases

open InfiniteProjectionCorner SigmaFiniteProjectionCorner Candidate2AlgebraCorner
set_option maxHeartbeats 650000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Finiteness descends to subprojections: append the missing projection to
a corner isometry to test finiteness in the larger projection. -/
theorem finite_of_subprojection (M : VonNeumannAlgebra H)
    {p q : Op} (hpM : p ∈ M) (hqM : q ∈ M) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p * q = q) (hfin : IsFinite M p) : IsFinite M q := by
  intro v hvM hv hqv
  let r := p - q
  have hqp : q * p = q := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hpq
  have hr : IsStarProjection r := hq.sub_of_mul_eq_left hp hqp
  have hrM : r ∈ M := sub_mem hpM hqM
  have hqr : q * r = 0 := by change q * (p - q) = 0; rw [mul_sub, hqp, hq.isIdempotentElem.eq, sub_self]
  have hrq : r * q = 0 := by change (p - q) * q = 0; rw [sub_mul, hpq, hq.isIdempotentElem.eq, sub_self]
  have hvr : v * r = 0 := by
    calc
      _ = (v * q) * r := by rw [mul_initial_eq_self hq hv]
      _ = 0 := by rw [mul_assoc, hqr, mul_zero]
  have hrv : r * v = 0 := by
    calc
      _ = r * (q * v) := by rw [hqv]
      _ = 0 := by rw [← mul_assoc, hrq, zero_mul]
  have hvsr : star v * r = 0 := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq, star_zero] using congrArg star hrv
  have hrvs : r * star v = 0 := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq, star_zero] using congrArg star hvr
  let w := v + r
  have hwM : w ∈ M := add_mem hvM hrM
  have hwi : star w * w = p := by
    change star (v + r) * (v + r) = p
    rw [star_add, hr.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add,
      hv, hvsr, hrv, hr.isIdempotentElem.eq, add_zero, zero_add]
    exact add_sub_cancel _ _
  have hpv : p * v = v := by rw [← hqv, ← mul_assoc, hpq, hqv]
  have hpr : p * r = r := by change p * (p - q) = p - q; rw [mul_sub, hp.isIdempotentElem.eq, hpq]
  have hwp : p * w = w := by simp only [w, mul_add, hpv, hpr]
  have hwf := hfin w hwM hwi hwp
  change (v + r) * star (v + r) = p at hwf
  rw [star_add, hr.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add,
    hvr, hrvs, hr.isIdempotentElem.eq, add_zero, zero_add] at hwf
  exact add_right_cancel (hwf.trans (add_sub_cancel q p).symm)

/-- Proper infiniteness as a concrete witness provides the actual pair
of corner isometries already in the algebra of operators on the range. -/
theorem exists_corner_isometries (M : VonNeumannAlgebra H) (q : M.toStarSubalgebra)
    (hq : IsStarProjection q) (hinf : IsProperlyInfinite M q.val) :
    ∃ u v : (corner M q hq).toStarSubalgebra, star u * u = 1 ∧ star v * v = 1 ∧ star v * u = 0 := by
  obtain ⟨U, hUM, V, hVM, hUi, hVi, hUq, hVq, huv⟩ := hinf
  let u : M.toStarSubalgebra := ⟨U, hUM⟩
  let v : M.toStarSubalgebra := ⟨V, hVM⟩
  let Uc := compression M q hq u
  let Vc := compression M q hq v
  have hq' : IsStarProjection q.val := hq.map M.toStarSubalgebra.subtype
  have hU : embedding M q hq Uc = u := by
    rw [embedding_compression]
    exact Subtype.ext (by change q.val * U * q.val = U; rw [hUq, mul_initial_eq_self hq' hUi])
  have hV : embedding M q hq Vc = v := by
    rw [embedding_compression]
    exact Subtype.ext (by change q.val * V * q.val = V; rw [hVq, mul_initial_eq_self hq' hVi])
  refine ⟨Uc, Vc, ?_, ?_, ?_⟩
  · apply embedding_injective M q hq
    rw [map_mul, map_star, hU, embedding_unit]
    exact Subtype.ext hUi
  · apply embedding_injective M q hq
    rw [map_mul, map_star, hV, embedding_unit]
    exact Subtype.ext hVi
  · apply embedding_injective M q hq
    rw [map_mul, map_star, hV, hU, map_zero]
    exact Subtype.ext huv

/-- Local finite/σ-finite versus properly infinite alternatives on
every nonzero projection. This is not a claim of a trace or of a
central type decomposition. -/
theorem exists_recognizable_corner (M : VonNeumannAlgebra H) (p : M.toStarSubalgebra)
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ (q : M.toStarSubalgebra) (hq : IsStarProjection q), q ≠ 0 ∧ p * q = q ∧
      ((IsFinite M q.val ∧ HasFaithfulNormalState (corner M q hq)) ∨
        (∃ u v : (corner M q hq).toStarSubalgebra,
          star u * u = 1 ∧ star v * v = 1 ∧ star v * u = 0)) := by
  classical
  have hp' : IsStarProjection p.val := hp.map M.toStarSubalgebra.subtype
  by_cases hf : IsFinite M p.val
  · obtain ⟨q, hq, hq0, hpq, hσ⟩ := exists_sigmaFinite_below M p hp hp0
    exact ⟨q, hq, hq0, hpq, Or.inl
      ⟨finite_of_subprojection M p.property q.property hp' (hq.map M.toStarSubalgebra.subtype)
        (congrArg Subtype.val hpq) hf, hσ⟩⟩
  · obtain ⟨Q, hQM, hQ, hQ0, hpQ, hQI⟩ :=
      exists_properlyInfinite_below_infinite M p.property hp' hf
    let q : M.toStarSubalgebra := ⟨Q, hQM⟩
    have hq : IsStarProjection q := by
      rw [isStarProjection_iff']
      exact ⟨Subtype.ext hQ.isIdempotentElem.eq, Subtype.ext hQ.isSelfAdjoint.star_eq⟩
    exact ⟨q, hq, (fun h => hQ0 (congrArg Subtype.val h)), Subtype.ext hpQ,
      Or.inr (exists_corner_isometries M q hq hQI)⟩

end ExpectationGap.ProjectionCornerCases
