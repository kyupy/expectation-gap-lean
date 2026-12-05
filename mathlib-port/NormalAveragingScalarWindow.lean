import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Scalar gliding-hump windows along an arbitrary directed filter

The chosen sequence of indices is only increasing; it need not be cofinal.
The same column is tested at both endpoints of each window. A finite square
budget for these observations rules out failure of uniform convergence.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace ExpectationGap.NormalAveragingWindow

variable {ι A V : Type*} [Preorder ι] [SeminormedAddCommGroup V]

/-- If individual observations go to zero but uniform convergence fails at
`ε`, choose adjacent ordered windows with oscillation at least `ε/2`. -/
theorem select_windows {l : Filter ι} (htail : ∀ i, ∀ᶠ j in l, i ≤ j)
    (g : A → ι → V) (hzero : ∀ a, Tendsto (g a) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hbad : ¬ ∀ᶠ i in l, ∀ a, ‖g a i‖ < ε) :
    ∃ i : ℕ → ι, ∃ a : ℕ → A, Monotone i ∧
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
  let B := {p : ι × A // ε ≤ ‖g p.2 p.1‖}
  let b₀ : B := ⟨(i₀, a₀), h₀⟩
  have step (b : B) :
      ∃ d : B, b.val.1 ≤ d.val.1 ∧ ‖g b.val.2 d.val.1‖ < ε / 2 := by
    have hsmall : ∀ᶠ j in l, ‖g b.val.2 j‖ < ε / 2 := by
      simpa only [dist_zero_right] using
        (Metric.tendsto_nhds.mp (hzero b.val.2)) (ε / 2) (half_pos hε)
    obtain ⟨j, a, hj, ha⟩ := pick _ ((htail b.val.1).and hsmall)
    exact ⟨⟨(j, a), ha⟩, hj⟩
  let next (b : B) := Classical.choose (step b)
  let w : ℕ → B := fun n => Nat.rec b₀ (fun _ b => next b) n
  let i : ℕ → ι := fun n => (w n).val.1
  let a : ℕ → A := fun n => (w n).val.2
  have hn (n : ℕ) : i n ≤ i (n + 1) ∧ ‖g (a n) (i (n + 1))‖ < ε / 2 :=
    Classical.choose_spec (step (w n))
  have hb (n : ℕ) : ε ≤ ‖g (a n) (i n)‖ := (w n).property
  refine ⟨i, a, monotone_nat_of_le_succ (fun n => (hn n).1), hb,
    (fun n => (hn n).2), ?_⟩
  intro n
  have htri : ‖g (a n) (i n)‖ ≤
      ‖g (a n) (i n) - g (a n) (i (n + 1))‖ + ‖g (a n) (i (n + 1))‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (g (a n) (i n) - g (a n) (i (n + 1))) (g (a n) (i (n + 1)))
  linarith [hb n, (hn n).2]

/-- A common square budget over all finite consecutive windows. Repetition of
columns is allowed, so no distinctness premise is needed in the selection. -/
def HasWindowSquareBound (g : A → ι → V) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1) → ι) (a : Fin n → A), Monotone i →
    ∑ k : Fin n, ‖g (a k) (i k.castSucc) - g (a k) (i k.succ)‖ ^ 2 ≤ C

/-- Individual convergence and a square-window bound imply a uniform tail. -/
theorem eventually_uniform_norm_lt {l : Filter ι} (htail : ∀ i, ∀ᶠ j in l, i ≤ j)
    (g : A → ι → V) (hzero : ∀ a, Tendsto (g a) l (𝓝 0)) {C : ℝ}
    (hcap : HasWindowSquareBound g C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a, ‖g a i‖ < ε := by
  by_contra hbad
  obtain ⟨i, a, hi, -, -, hgap⟩ := select_windows htail g hzero hε hbad
  let c : ℝ := (ε / 2) ^ 2
  have hc : 0 < c := pow_pos (half_pos hε) 2
  obtain ⟨n, hn⟩ := exists_nat_gt (C / c)
  let ix : Fin (n + 1) → ι := fun k => i k.val
  let col : Fin n → A := fun k => a k.val
  have hix : Monotone ix := fun _ _ h => hi h
  have hsum : (n : ℝ) * c ≤
      ∑ k : Fin n, ‖g (col k) (ix k.castSucc) - g (col k) (ix k.succ)‖ ^ 2 := by
    calc
      _ = ∑ _k : Fin n, c := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (half_pos hε).le (hgap k.val) 2
  exact (not_lt_of_ge (hsum.trans (hcap n ix col hix))) ((div_lt_iff₀ hc).mp hn)

theorem tendstoUniformly_zero {l : Filter ι} (htail : ∀ i, ∀ᶠ j in l, i ≤ j)
    (g : A → ι → V) (hzero : ∀ a, Tendsto (g a) l (𝓝 0)) {C : ℝ}
    (hcap : HasWindowSquareBound g C) :
    TendstoUniformly (fun i a => g a i) (fun _ => 0) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  simpa only [dist_zero_left] using eventually_uniform_norm_lt htail g hzero hcap hε

/-- In particular, the base filter can be `atTop` of any directed preorder. -/
theorem tendstoUniformly_zero_atTop (g : A → ι → V)
    (hzero : ∀ a, Tendsto (g a) atTop (𝓝 0)) {C : ℝ} (hcap : HasWindowSquareBound g C) :
    TendstoUniformly (fun i a => g a i) (fun _ => 0) atTop :=
  tendstoUniformly_zero eventually_ge_atTop g hzero hcap

/-- Linear observers turn the difference of the two endpoint observations into the
observation of the operator difference. This is the shape of the row budget. -/
theorem tendstoUniformly_observer_zero_atTop {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (e : ι → E) (g : A → E →L[ℂ] ℂ)
    (hzero : ∀ a, Tendsto (fun i => g a (e i)) atTop (𝓝 0)) (C : ℝ)
    (hcap : ∀ (n : ℕ) (i : Fin (n + 1) → ι) (a : Fin n → A), Monotone i →
      ∑ k : Fin n, ‖g (a k) (e (i k.castSucc) - e (i k.succ))‖ ^ 2 ≤ C) :
    TendstoUniformly (fun i a => g a (e i)) (fun _ => 0) atTop := by
  apply tendstoUniformly_zero_atTop (fun a i => g a (e i)) hzero (C := C)
  intro n i a hi
  simpa only [map_sub] using hcap n i a hi

end ExpectationGap.NormalAveragingWindow
