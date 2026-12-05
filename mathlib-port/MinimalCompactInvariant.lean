import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Zorn

/-! Minimal invariant compact subsets, with an extra intersection-stable
property (for example convexity on a weak vector space). -/

open Set

namespace ExpectationGap.MinimalCompactInvariant

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem exists_minimal (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (P : Set X → Prop) (hPK : P K)
    (hPi : ∀ (c : Set (Set X)), c.Nonempty → (∀ C ∈ c, P C) → P (⋂₀ c)) :
    ∃ S : Set X, S ⊆ K ∧ S.Nonempty ∧ IsCompact S ∧ P S ∧
      ∀ C : Set X, C ⊆ S → C.Nonempty → IsCompact C → P C → C = S := by
  let good : Set (Set X) := {C | C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ P C}
  have hgood : K ∈ good := ⟨Subset.rfl,hKne,hK,hPK⟩
  have chainLower : ∀ c ⊆ good, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ good, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hchain hcne
    obtain ⟨C₀,hC₀⟩ := hcne
    let : Nonempty c := ⟨⟨C₀,hC₀⟩⟩
    have hp (C : c) : C.val ∈ good := hc C.property
    have hdir : Directed (· ⊇ ·) (fun C : c => C.val) := by
      intro a b
      by_cases hab : a = b
      · subst b
        exact ⟨a,Subset.rfl,Subset.rfl⟩
      · have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        rcases hchain a.property b.property hval with h | h
        · exact ⟨a,Subset.rfl,h⟩
        · exact ⟨b,h,Subset.rfl⟩
    have hine : (⋂ C : c, C.val).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun C : c => C.val) hdir
        (fun C => (hp C).2.1) (fun C => (hp C).2.2.1) (fun C => (hp C).2.2.1.isClosed)
    have hic : IsCompact (⋂ C : c, C.val) := by
      have hclosed : IsClosed (⋂ C : c, C.val) := isClosed_iInter fun C => (hp C).2.2.1.isClosed
      exact hK.of_isClosed_subset hclosed
        ((iInter_subset _ (⟨C₀,hC₀⟩ : c)).trans (hc hC₀).1)
    have hS_eq : ⋂₀ c = ⋂ C : c, C.val := by
      ext x
      simp only [Set.mem_sInter,Set.mem_iInter,Subtype.forall]
    refine ⟨⋂₀ c, ⟨?_, hS_eq.symm ▸ hine, hS_eq.symm ▸ hic, hPi c ⟨C₀,hC₀⟩ ?_⟩, ?_⟩
    · exact (sInter_subset_of_mem hC₀).trans (hc hC₀).1
    · exact fun C hC => (hc hC).2.2.2
    · exact fun C hC => sInter_subset_of_mem hC
  obtain ⟨S, _, hS⟩ := zorn_superset_nonempty good chainLower K hgood
  obtain ⟨hSK,hSne,hSc,hSP⟩ := hS.prop
  exact ⟨S,hSK,hSne,hSc,hSP,fun C hCS hCne hCc hCP =>
    hCS.antisymm (hS.le_of_le ⟨hCS.trans hSK,hCne,hCc,hCP⟩ hCS)⟩

end ExpectationGap.MinimalCompactInvariant
