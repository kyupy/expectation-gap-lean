import TriangularSelection
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Neighborhoods

/-! API-reviewed Mathlib v4.36 draft, not yet replayed. -/
open Filter
open scoped Topology

namespace Candidate2Triangular

theorem selectOfEventually {α : Type*} (L : Filter α) [L.NeBot]
    {P : α → Prop} {R : α → α → Prop}
    (hP : ∀ᶠ a in L, P a)
    (hR : ∀ a, P a → ∀ᶠ b in L, R a b) (n : ℕ) :
    ∃ f : Fin n → α, Good P R f := by
  apply select (n := n)
  intro m f hf
  have hAll : ∀ᶠ b in L, ∀ i : Fin m, R (f i) b :=
    Filter.eventually_all.2 fun i => hR (f i) (hf.1 i)
  exact (hP.and hAll).exists

theorem selectFiniteTests {α κ V : Type*} [Finite κ] [TopologicalSpace V]
    (L : Filter α) [L.NeBot]
    (value : κ → α → α → V) (middle : κ → α → V) (target : κ → V)
    (U : κ → Set V)
    (hOpen : ∀ k, IsOpen (U k)) (hTarget : ∀ k, target k ∈ U k)
    (hInner : ∀ k a, Tendsto (value k a) L (𝓝 (middle k a)))
    (hOuter : ∀ k, Tendsto (middle k) L (𝓝 (target k))) (n : ℕ) :
    ∃ f : Fin n → α,
      (∀ i k, middle k (f i) ∈ U k) ∧
      (∀ i j, i < j → ∀ k, value k (f i) (f j) ∈ U k) := by
  change ∃ f : Fin n → α, Good
    (fun a => ∀ k, middle k a ∈ U k)
    (fun a b => ∀ k, value k a b ∈ U k) f
  refine selectOfEventually L ?_ ?_ n
  · exact Filter.eventually_all.2 fun k =>
      (hOuter k).eventually_mem ((hOpen k).mem_nhds (hTarget k))
  · intro a ha
    exact Filter.eventually_all.2 fun k =>
      (hInner k a).eventually_mem ((hOpen k).mem_nhds (ha k))

end Candidate2Triangular
