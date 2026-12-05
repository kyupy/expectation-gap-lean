import ReplicaReversal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scalar limit used after compressing each finite matrix floor.
The finite hypothesis is an inequality for each injective labeling, not
a lower bound for a limit. The true diagonal is replaced by a uniform
upper bound D; its entire contribution disappears after compression. -/
open Filter
open scoped BigOperators Topology
namespace ExpectationGap.ReplicaFloorLimit
open ReplicaReversal
noncomputable section
variable {I d : Type*} [Fintype d] [DecidableEq d]
private abbrev Pair (d : Type*) := d × d

/-- Unnormalized quadratic observation of the compressed big matrix
with the true diagonal replaced by an upper bound. The outer scaling
k² accounts for input cloning and output compression. -/
def term {k : ℕ} (v : Pair d → I → I → ℝ) (D : ℝ) (f : Fin k × d → I)
    (p : Pair d) (r s : Fin k) : ℝ :=
  if (r,p.1) = (s,p.2) then D else v p (f (r,p.1)) (f (s,p.2))

def total {k : ℕ} (v : Pair d → I → I → ℝ) (D : ℝ) (f : Fin k × d → I) : ℝ :=
  ∑ p : Pair d, ∑ r, ∑ s, term v D f p r s

theorem limit_floor_of_finite_replicas (L : Filter I) [L.NeBot] (hfree : ∀ a, ∀ᶠ b in L, a ≠ b)
    (v : Pair d → I → I → ℝ) (m : Pair d → I → ℝ) (t : Pair d → ℝ)
    (flip : Pair d → Pair d) (hswap : ∀ p a b, v p b a = v (flip p) a b)
    (hin : ∀ p a, Tendsto (v p a) L (𝓝 (m p a))) (hout : ∀ p, Tendsto (m p) L (𝓝 (t p)))
    (D floor : ℝ)
    (hfinite : ∀ k : ℕ, 0 < k → ∀ f : Fin k × d → I, Function.Injective f →
      (k : ℝ)^2 * floor ≤ total v D f) :
    floor ≤ ∑ p, (t p + t (flip p)) / 2 := by
  classical
  let z (p : Pair d) := (t p + t (flip p)) / 2
  let B (p : Pair d) := max 0 (D - z p)
  let N := Fintype.card (Pair d)
  let M := ∑ p : Pair d, B p
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := (η/2) / ((N:ℝ)+1)
  have hε : 0 < ε := div_pos (half_pos hη) (by positivity)
  have hNε : (N:ℝ)*ε ≤ η/2 := by
    have hh := div_mul_cancel₀ (η/2) (show (N:ℝ)+1 ≠ 0 by positivity)
    change ε * ((N:ℝ)+1) = η/2 at hh
    nlinarith [hε]
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (M/(η/2)))
  have hkR : 0 < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have hkN : 0 < k := Nat.cast_pos.mp hkR
  have hsmall : M < (η/2) * (k:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (half_pos hη)).mp ((le_max_right _ _).trans_lt hk)
  let E := Fintype.equivFin (Fin k × d)
  obtain ⟨g,hg,happrox⟩ := select_reversed_tests L hfree v m t flip hswap hin hout
    (Fintype.card (Fin k × d)) hε
  let f (p : Fin k × d) := g (E p)
  let f' (p : Fin k × d) := g (E p).rev
  have hf : Function.Injective f := hg.comp E.injective
  have hf' : Function.Injective f' := hg.comp (Fin.rev_injective.comp E.injective)
  have hp (p : Pair d) (r s : Fin k) :
      term v D f p r s + term v D f' p r s ≤
      2*(z p+ε) + (if r=s then 2*B p else 0) := by
    by_cases he : (r,p.1) = (s,p.2)
    · have hrs : r=s := congrArg Prod.fst he
      unfold term
      rw [ite_eq_left he, ite_eq_left he, ite_eq_left hrs]
      have hb := le_max_right 0 (D-z p)
      change D - z p ≤ B p at hb
      linarith
    · have hne := fun h => he (E.injective h)
      have hu := (abs_lt.mp (happrox (E (r,p.1)) (E (s,p.2)) hne p)).2
      change (v p (f (r,p.1)) (f (s,p.2)) + v p (f' (r,p.1)) (f' (s,p.2)))/2 - z p < ε at hu
      simp only [term, he, ↓reduceIte]
      split_ifs <;> linarith [show 0 ≤ B p from le_max_left _ _]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun r _ => Finset.sum_le_sum (s := Finset.univ) (fun s _ => hp p r s)))
  have heSum : ∀ p : Pair d, (∑ r : Fin k, ∑ s : Fin k,
      (2*(z p+ε) + if r=s then 2*B p else 0)) =
      (k:ℝ)^2 * (2*(z p+ε)) + (k:ℝ)*(2*B p) := by
    intro p
    simp [Finset.sum_add_distrib]; ring
  have hsum2 : total v D f + total v D f' ≤
      (k:ℝ)^2*(2*((∑ p, z p) + (N:ℝ)*ε)) + (k:ℝ)*(2*M) := by
    calc
      _ ≤ ∑ p : Pair d, ∑ r : Fin k, ∑ s : Fin k,
          (2*(z p+ε) + if r=s then 2*B p else 0) := by
        simpa only [total, Finset.sum_add_distrib] using hsum
      _ = _ := by
        simp_rw [heSum]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, N, M]
  have hmain := (add_le_add (hfinite k hkN f hf) (hfinite k hkN f' hf')).trans hsum2
  have hscale : 0 < 2*(k:ℝ)^2 := by positivity
  apply (le_of_mul_le_mul_left (a := 2*(k:ℝ)^2) _ hscale)
  change (2*(k:ℝ)^2)*floor ≤ (2*(k:ℝ)^2)*( (∑ p, z p) + η)
  nlinarith [mul_le_mul_of_nonneg_left hNε (sq_nonneg (k:ℝ)), mul_lt_mul_of_pos_left hsmall hkR]

end
end ExpectationGap.ReplicaFloorLimit
