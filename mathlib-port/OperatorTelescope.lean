import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Finite operator telescopes

The order is the genuine positive order of a unital C*-algebra. Neither the
members of a chain nor their successive differences have to commute. The
endpoint version allows omitted terms and positive operators smaller than
the gaps. In particular it applies to separated windows in a decreasing net.
-/

open scoped BigOperators

namespace Candidate2Telescope

/-- Telescoping is additive; it requires neither an order nor multiplication. -/
theorem sum_adjacent_sub {G : Type*} [AddCommGroup G] {n : ℕ}
    (e : Fin (n + 1) → G) :
    ∑ i : Fin n, (e i.castSucc - e i.succ) = e 0 - e (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr
    ((Fin.sum_univ_castSucc e).symm.trans (Fin.sum_univ_succ e))

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The square of one effect lies between zero and that effect. -/
theorem effect_sq_bounds {a : A} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ a ^ 2 ∧ a ^ 2 ≤ a := by
  have hs : star a = a := (IsSelfAdjoint.of_nonneg ha0).star_eq
  constructor
  · simpa only [pow_two, hs] using star_mul_self_nonneg a
  · simpa only [pow_two] using CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha0
      ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).2 ha1)

/-- A selected family of positive operators dominated by successive gaps has
square mass bounded by the difference between the first and the last effects.
Only the endpoint effect bounds are assumed. -/
theorem sum_sq_le_endpoints {n : ℕ} (e : Fin (n + 1) → A) (he : Antitone e)
    (hlast : 0 ≤ e (Fin.last n)) (hfirst : e 0 ≤ 1) (g : Fin n → A)
    (hg0 : ∀ i, 0 ≤ g i) (hgap : ∀ i, g i ≤ e i.castSucc - e i.succ)
    (s : Finset (Fin n)) :
    ∑ i ∈ s, g i ^ 2 ≤ e 0 - e (Fin.last n) := by
  have hsucc (i : Fin n) : 0 ≤ e i.succ := hlast.trans (he (Fin.le_last _))
  have hunit (i : Fin n) : g i ≤ 1 :=
    (hgap i).trans ((sub_le_self _ (hsucc i)).trans ((he (Fin.zero_le _)).trans hfirst))
  calc
    _ ≤ ∑ i ∈ s, (e i.castSucc - e i.succ) :=
      Finset.sum_le_sum fun i _ ↦ ((effect_sq_bounds (hg0 i) (hunit i)).2.trans (hgap i))
    _ ≤ ∑ i : Fin n, (e i.castSucc - e i.succ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun i _ _ ↦ (hg0 i).trans (hgap i)
    _ = _ := sum_adjacent_sub e

/-- The entire row of squared successive differences is bounded by its
starting effect, hence by one. This includes the empty row. -/
theorem adjacent_square_budget {n : ℕ} (e : Fin (n + 1) → A) (he : Antitone e)
    (hlast : 0 ≤ e (Fin.last n)) (hfirst : e 0 ≤ 1) :
    (∑ i : Fin n, (e i.castSucc - e i.succ) ^ 2) ≤ e 0 ∧ e 0 ≤ 1 := by
  refine ⟨?_, hfirst⟩
  exact (sum_sq_le_endpoints e he hlast hfirst (fun i ↦ e i.castSucc - e i.succ)
    (fun i ↦ sub_nonneg.mpr (he (Fin.castSucc_le_succ i))) (fun _ ↦ le_rfl)
    Finset.univ).trans (sub_le_self _ hlast)

/-- Separated windows in an arbitrary decreasing net: window `i` starts at
`u i.castSucc` and finishes at `v i`, before the next cut `u i.succ`.
There is no countability, total-order, or commutativity hypothesis. -/
theorem window_square_budget {I : Type*} [Preorder I] {n : ℕ}
    (e : I → A) (he : Antitone e) (u : Fin (n + 1) → I) (v : Fin n → I)
    (hlo : ∀ i, u i.castSucc ≤ v i) (hhi : ∀ i, v i ≤ u i.succ)
    (hlast : 0 ≤ e (u (Fin.last n))) (hfirst : e (u 0) ≤ 1)
    (s : Finset (Fin n)) :
    ∑ i ∈ s, (e (u i.castSucc) - e (v i)) ^ 2 ≤ e (u 0) - e (u (Fin.last n)) := by
  have hu : Monotone u := Fin.monotone_iff_le_succ.mpr fun i ↦ (hlo i).trans (hhi i)
  exact sum_sq_le_endpoints (e ∘ u) (he.comp_monotone hu) hlast hfirst _
    (fun i ↦ sub_nonneg.mpr (he (hlo i)))
    (fun i ↦ sub_le_sub_left (he (hhi i)) _) s

end Candidate2Telescope
