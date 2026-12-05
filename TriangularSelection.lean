import Std

/-! Finite ordered selection from a one-step extension rule. -/

universe u
namespace Candidate2Triangular

def Good {α : Type u} (P : α → Prop) (R : α → α → Prop) {n : Nat}
    (f : Fin n → α) : Prop :=
  (∀ i, P (f i)) ∧ ∀ i j, i < j → R (f i) (f j)

theorem extend {α : Type u} {P : α → Prop} {R : α → α → Prop}
    {n : Nat} {f : Fin n → α} (hf : Good P R f) {x : α} (hx : P x)
    (hforward : ∀ i, R (f i) x) :
    ∃ g : Fin (n + 1) → α, Good P R g ∧
      (∀ i : Fin n, g i.castSucc = f i) ∧ g (Fin.last n) = x := by
  let g : Fin (n + 1) → α := Fin.lastCases x f
  have hcast (i : Fin n) : g i.castSucc = f i := Fin.lastCases_castSucc i
  have hlast : g (Fin.last n) = x := Fin.lastCases_last
  refine ⟨g, ⟨?_, ?_⟩, hcast, hlast⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [hlast] using hx
    | cast i => simpa only [hcast] using hf.1 i
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact False.elim (Nat.lt_irrefl _ hij)
      | cast j =>
        exact False.elim (Nat.lt_asymm (Fin.castSucc_lt_last j) hij)
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [hcast, hlast] using hforward i
      | cast j =>
        simpa only [hcast] using hf.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem select {α : Type u} {P : α → Prop} {R : α → α → Prop}
    (next : ∀ (n : Nat) (f : Fin n → α), Good P R f →
          ∃ x, P x ∧ ∀ i, R (f i) x) (n : Nat) :
    ∃ f : Fin n → α, Good P R f := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ⟨?_, ?_⟩⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx, hforward⟩ := next n f hf
    obtain ⟨g, hg, _⟩ := extend hf hx hforward
    exact ⟨g, hg⟩

theorem injective_of_good_neq {α : Type u} {P : α → Prop} {R : α → α → Prop}
    {n : Nat} {f : Fin n → α}
    (hf : Good P (fun x y => x ≠ y ∧ R x y) f) : Function.Injective f := by
  intro i j h
  have hn₁ : ¬ i < j := fun hij => (hf.2 i j hij).1 h
  have hn₂ : ¬ j < i := fun hji => (hf.2 j i hji).1 h.symm
  apply Fin.ext
  omega

end Candidate2Triangular

#print axioms Candidate2Triangular.extend
#print axioms Candidate2Triangular.select
#print axioms Candidate2Triangular.injective_of_good_neq
