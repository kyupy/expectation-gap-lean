import NormalAveragingScalarWindow
import TriangularSelectionFilter

/-! Gliding-hump windows that never reuse a row/column index, and injective
triangular samples along a common free filter. The repeated-index square
bound is not assumed. -/

open Filter
open scoped Topology BigOperators

namespace ExpectationGap.DistinctExtractionWindows

variable {ι A V : Type*} [Preorder ι] [SeminormedAddCommGroup V]

/-- Failure of uniform convergence produces pairwise distinct observers.
At each later cut all observers previously used are already small. -/
theorem select_distinct_windows {l : Filter ι} (htail : ∀ i, ∀ᶠ j in l, i ≤ j)
    (g : A → ι → V) (hzero : ∀ a, Tendsto (g a) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hbad : ¬ ∀ᶠ i in l, ∀ a, ‖g a i‖ < ε) :
    ∃ i : ℕ → ι, ∃ a : ℕ → A, Monotone i ∧ Function.Injective a ∧
      (∀ n, ε ≤ ‖g (a n) (i n)‖) ∧
      (∀ n, ‖g (a n) (i (n + 1))‖ < ε / 2) ∧
      (∀ n, ε / 2 ≤ ‖g (a n) (i n) - g (a n) (i (n + 1))‖) := by
  classical
  have pick (p : ι → Prop) (hp : ∀ᶠ i in l, p i) :
      ∃ i a, p i ∧ ε ≤ ‖g a i‖ := by
    by_contra h
    apply hbad
    exact hp.mono fun i hi a => lt_of_not_ge fun hlarge => h ⟨i, a, hi, hlarge⟩
  obtain ⟨i₀, a₀, -, h₀⟩ := pick (fun _ => True) (Eventually.of_forall fun _ => trivial)
  let B := {p : ι × A × Finset A // ε ≤ ‖g p.2.1 p.1‖ ∧ p.2.1 ∉ p.2.2}
  let b₀ : B := ⟨(i₀, a₀, ∅), h₀, Finset.notMem_empty _⟩
  have hsmall (a : A) : ∀ᶠ j in l, ‖g a j‖ < ε / 2 := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (hzero a)) (ε / 2) (half_pos hε)
  have step (b : B) : ∃ d : B, b.val.1 ≤ d.val.1 ∧
      ‖g b.val.2.1 d.val.1‖ < ε / 2 ∧
      d.val.2.2 = insert b.val.2.1 b.val.2.2 := by
    let S := insert b.val.2.1 b.val.2.2
    have hS : ∀ᶠ j in l, ∀ a ∈ S, ‖g a j‖ < ε / 2 := by
      exact (Filter.eventually_all.2 fun a : S => hsmall a.val).mono fun j hj a ha => hj ⟨a, ha⟩
    obtain ⟨j, a, hj, ha⟩ := pick _ ((htail b.val.1).and hS)
    have hna : a ∉ S := fun has => by linarith [hj.2 a has]
    exact ⟨⟨(j, a, S), ha, hna⟩, hj.1, hj.2 _ (Finset.mem_insert_self _ _), rfl⟩
  let w : ℕ → B := fun n => Nat.rec b₀ (fun _ b => Classical.choose (step b)) n
  let i : ℕ → ι := fun n => (w n).val.1
  let a : ℕ → A := fun n => (w n).val.2.1
  let S : ℕ → Finset A := fun n => (w n).val.2.2
  have hn (n : ℕ) : i n ≤ i (n + 1) ∧ ‖g (a n) (i (n + 1))‖ < ε / 2 ∧
      S (n + 1) = insert (a n) (S n) :=
    Classical.choose_spec (step (w n))
  have hmem (p q : ℕ) (hpq : p < q) : a p ∈ S q := by
    induction q with
    | zero => omega
    | succ q ih =>
      rw [(hn q).2.2]
      by_cases he : p = q
      · rw [he]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (by omega))
  have hnot (r : ℕ) : a r ∉ S r := (w r).property.2
  have hinj : Function.Injective a := by
    intro p q hpq
    rcases lt_trichotomy p q with h | h | h
    · exact False.elim (hnot q (hpq ▸ hmem p q h))
    · exact h
    · exact False.elim (hnot p (hpq.symm ▸ hmem q p h))
  have hb (n : ℕ) : ε ≤ ‖g (a n) (i n)‖ := (w n).property.1
  refine ⟨i, a, monotone_nat_of_le_succ (fun n => (hn n).1), hinj, hb,
    (fun n => (hn n).2.1), ?_⟩
  intro n
  have htri : ‖g (a n) (i n)‖ ≤
      ‖g (a n) (i n) - g (a n) (i (n + 1))‖ + ‖g (a n) (i (n + 1))‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (g (a n) (i n) - g (a n) (i (n + 1))) (g (a n) (i (n + 1)))
  linarith [hb n, (hn n).2.1]

/-- A square budget is required only on finite distinct observer lists. -/
def HasDistinctWindowSquareBound (g : A → ι → V) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1) → ι) (a : Fin n → A), Monotone i → Function.Injective a →
    ∑ k : Fin n, ‖g (a k) (i k.castSucc) - g (a k) (i k.succ)‖ ^ 2 ≤ C

/-- The distinct-index square budget is enough for uniform vanishing. -/
theorem eventually_uniform_norm_lt_of_distinct_bound {l : Filter ι}
    (htail : ∀ i, ∀ᶠ j in l, i ≤ j)
    (g : A → ι → V) (hzero : ∀ a, Tendsto (g a) l (𝓝 0)) {C : ℝ}
    (hcap : HasDistinctWindowSquareBound g C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a, ‖g a i‖ < ε := by
  by_contra hbad
  obtain ⟨i, a, hi, ha, -, -, hgap⟩ := select_distinct_windows htail g hzero hε hbad
  let c : ℝ := (ε / 2) ^ 2
  have hc : 0 < c := pow_pos (half_pos hε) 2
  obtain ⟨n, hn⟩ := exists_nat_gt (C / c)
  let ix : Fin (n + 1) → ι := fun k => i k.val
  let col : Fin n → A := fun k => a k.val
  have hix : Monotone ix := fun _ _ h => hi h
  have hcol : Function.Injective col := fun _ _ h => Fin.ext (ha h)
  have hsum : (n : ℝ) * c ≤
      ∑ k : Fin n, ‖g (col k) (ix k.castSucc) - g (col k) (ix k.succ)‖ ^ 2 := by
    calc
      _ = ∑ _k : Fin n, c := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (half_pos hε).le (hgap k.val) 2
  exact (not_lt_of_ge (hsum.trans (hcap n ix col hix hcol))) ((div_lt_iff₀ hc).mp hn)


/-- Triangular finite samples may be chosen injectively from a common free
filter. This is the exact distinct-unit form of the selection argument. -/
theorem select_injective_finite_tests {α κ W : Type*} [Finite κ] [TopologicalSpace W]
    (L : Filter α) [L.NeBot] (hfree : ∀ a, ∀ᶠ b in L, a ≠ b)
    (value : κ → α → α → W) (middle : κ → α → W) (target : κ → W)
    (U : κ → Set W)
    (hOpen : ∀ k, IsOpen (U k)) (hTarget : ∀ k, target k ∈ U k)
    (hInner : ∀ k a, Tendsto (value k a) L (𝓝 (middle k a)))
    (hOuter : ∀ k, Tendsto (middle k) L (𝓝 (target k))) (n : ℕ) :
    ∃ f : Fin n → α, Function.Injective f ∧
      (∀ i k, middle k (f i) ∈ U k) ∧
      (∀ i j, i < j → ∀ k, value k (f i) (f j) ∈ U k) := by
  let P (a : α) := ∀ k, middle k a ∈ U k
  let R (a b : α) := ∀ k, value k a b ∈ U k
  have hP : ∀ᶠ a in L, P a := Filter.eventually_all.2 fun k =>
    (hOuter k).eventually_mem ((hOpen k).mem_nhds (hTarget k))
  have hR (a : α) (ha : P a) : ∀ᶠ b in L, a ≠ b ∧ R a b :=
    (hfree a).and (Filter.eventually_all.2 fun k =>
      (hInner k a).eventually_mem ((hOpen k).mem_nhds (ha k)))
  obtain ⟨f, hf⟩ := Candidate2Triangular.selectOfEventually L hP hR n
  exact ⟨f, Candidate2Triangular.injective_of_good_neq hf, hf.1, fun i j hij => (hf.2 i j hij).2⟩

/-- Every filter subordinate to the natural-number tail filter can
avoid each already chosen index; no extra ultrafilter choice is needed. -/
theorem nat_tail_filter_free {L : Filter ℕ} (hL : L ≤ atTop) :
    ∀ a, ∀ᶠ b in L, a ≠ b :=
  fun a => ((eventually_gt_atTop a).mono fun _ h => h.ne).filter_mono hL

 end ExpectationGap.DistinctExtractionWindows
