import TriangularSelection
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-! Finite relabeling and its reversed relabeling are two *different*
maps applied to the same big matrix. Averaging them, with triangular
tests on one injective sample, realizes the Hermitian part at every
ordered off-diagonal position with no numerical loss. -/
open Filter
open scoped Topology
namespace ExpectationGap.ReplicaReversal

variable {I K : Type*} [Finite K]

omit [Finite K] in
/-- Exact comparison before any replicas or limits are taken. The test
involution is intended to swap row/vector and column/vector and apply
star to the input. The take-real-part pairing then swaps exactly. -/
theorem reverse_average_control {n : ℕ} (f : Fin n → I)
    (v : K → I → I → ℝ) (flip : K → K) (t : K → ℝ) (ε : ℝ)
    (hswap : ∀ k a b, v k b a = v (flip k) a b)
    (hupper : ∀ i j, i < j → ∀ k, |v k (f i) (f j) - t k| < ε)
    {i j : Fin n} (hne : i ≠ j) (k : K) :
    |(v k (f i) (f j) + v k (f i.rev) (f j.rev)) / 2 -
      (t k + t (flip k)) / 2| < ε := by
  apply abs_lt.mpr
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [hswap k (f j.rev) (f i.rev)]
    have h₁ := abs_lt.mp (hupper i j hij k)
    have h₂ := abs_lt.mp (hupper j.rev i.rev (Fin.rev_lt_rev.mpr hij) (flip k))
    constructor <;> linarith
  · rw [hswap k (f j) (f i)]
    have h₁ := abs_lt.mp (hupper j i hji (flip k))
    have h₂ := abs_lt.mp (hupper i.rev j.rev (Fin.rev_lt_rev.mpr hji) k)
    constructor <;> linarith

/-- The same free filter and only two one-variable limit statements
produce a common injective labeling, valid simultaneously for all
replica positions, all test indices, and both orientations. -/
theorem select_reversed_tests (L : Filter I) [L.NeBot]
    (hfree : ∀ a, ∀ᶠ b in L, a ≠ b)
    (v : K → I → I → ℝ) (m : K → I → ℝ) (t : K → ℝ) (flip : K → K)
    (hswap : ∀ k a b, v k b a = v (flip k) a b)
    (hin : ∀ k a, Tendsto (v k a) L (𝓝 (m k a)))
    (hout : ∀ k, Tendsto (m k) L (𝓝 (t k)))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fin n → I, Function.Injective f ∧ ∀ i j, i ≠ j → ∀ k,
      |(v k (f i) (f j) + v k (f i.rev) (f j.rev)) / 2 -
        (t k + t (flip k)) / 2| < ε := by
  let P (a : I) := ∀ k, |m k a - t k| < ε
  let R (a b : I) := ∀ k, |v k a b - t k| < ε
  have hP : ∀ᶠ a in L, P a := eventually_all.2 fun k => by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hout k) ε hε)
  have hR (a : I) (ha : P a) : ∀ᶠ b in L, a ≠ b ∧ R a b := by
    apply (hfree a).and
    apply eventually_all.2; intro k
    have hU : IsOpen {x : ℝ | |x-t k| < ε} :=
      isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
    exact (hin k a).eventually_mem (hU.mem_nhds (ha k))
  obtain ⟨f,hf⟩ : ∃ f : Fin n → I, Candidate2Triangular.Good P (fun a b => a ≠ b ∧ R a b) f := by
    apply Candidate2Triangular.select
    intro l g hg
    exact (hP.and (eventually_all.2 fun i => hR (g i) (hg.1 i))).mono (fun b hb =>
      ⟨hb.1,fun i => hb.2 i⟩) |>.exists
  exact ⟨f,Candidate2Triangular.injective_of_good_neq hf,
    fun _ _ hij k => reverse_average_control f v flip t ε hswap
      (fun i j hij => (hf.2 i j hij).2) hij k⟩

end ExpectationGap.ReplicaReversal
