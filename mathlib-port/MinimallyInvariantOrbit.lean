import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-! The compact-minimal-set step of one-sided module averaging. No assumptions
about operator algebras, amenability or commuting maps go into this step. -/

namespace ExpectationGap.MinimalOrbit

open Set

variable {X ι : Type*} [TopologicalSpace X]

/-- Simultaneous forward invariance under an arbitrary family of self-maps. -/
def Invariant (step : ι → X → X) (K : Set X) : Prop :=
  ∀ i, MapsTo (step i) K K

/-- Minimality is among nonempty closed forward-invariant subsets. -/
structure IsMinimalInvariant (step : ι → X → X) (K : Set X) : Prop where
  nonempty : K.Nonempty
  closed : IsClosed K
  invariant : Invariant step K
  minimal : ∀ A ⊆ K, A.Nonempty → IsClosed A → Invariant step A → A = K

/-- A nonempty compact closed forward-invariant set contains a minimal one.
Even continuity of the individual maps is unnecessary here: it is used
upstream to see that the closure of an orbit is invariant. -/
theorem exists_minimalInvariant (step : ι → X → X) {S : Set X}
    (hSn : S.Nonempty) (hSc : IsCompact S) (hSl : IsClosed S)
    (hSi : Invariant step S) :
    ∃ K ⊆ S, IsCompact K ∧ IsMinimalInvariant step K := by
  let fam : Set (Set X) := {A | A ⊆ S ∧ A.Nonempty ∧ IsClosed A ∧ Invariant step A}
  have hS : S ∈ fam := ⟨Subset.rfl, hSn, hSl, hSi⟩
  have bound : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ fam, ∀ A ∈ c, B ⊆ A := by
    intro c hcf hc hcn
    have : Nonempty c := hcn.to_subtype
    have hd : DirectedOn (· ⊇ ·) c := by
      intro A hA B hB
      obtain (h | h) := hc.total hA hB
      · exact ⟨A, hA, Subset.rfl, h⟩
      · exact ⟨B, hB, h, Subset.rfl⟩
    obtain ⟨A₀, hA₀⟩ := hcn
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hA₀).trans (hcf hA₀).1, ?_, ?_, ?_⟩,
      fun _ hA => sInter_subset_of_mem hA⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hd (fun _ hA => (hcf hA).2.1)
        (fun _ hA => hSc.of_isClosed_subset (hcf hA).2.2.1 (hcf hA).1)
        (fun _ hA => (hcf hA).2.2.1)
    · exact isClosed_sInter fun _ hA => (hcf hA).2.2.1
    · intro i x hx
      exact mem_sInter.mpr fun A hA => (hcf hA).2.2.2 i (mem_sInter.mp hx A hA)
  obtain ⟨K, hKS, hK⟩ := zorn_superset_nonempty fam bound S hS
  have hp := hK.prop
  refine ⟨K, hKS, hSc.of_isClosed_subset hp.2.2.1 hKS, hp.2.1, hp.2.2.1, hp.2.2.2, ?_⟩
  intro A hAK hAn hAl hAi
  exact hK.eq_of_subset ⟨hAK.trans hKS, hAn, hAl, hAi⟩ hAK

/-- Every lower-semicontinuous observable nonincreasing under each step is
constant on a minimal invariant set. Lower semicontinuity only on that set
suffices. The same set works for any number of different observables. -/
theorem IsMinimalInvariant.observable_eq {step : ι → X → X} {K : Set X}
    (hK : IsMinimalInvariant step K) {β : Type*} [LinearOrder β] {f : X → β}
    (hf : LowerSemicontinuousOn f K) (hdec : ∀ i x, x ∈ K → f (step i x) ≤ f x)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  have hle {a b : X} (ha : a ∈ K) (hb : b ∈ K) : f a ≤ f b := by
    let A := K ∩ f ⁻¹' Iic (f b)
    have hA : A = K := by
      apply hK.minimal A inter_subset_left ⟨b, hb, le_rfl⟩
      · obtain ⟨v, hv, heq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic.mp hf) (f b)
        change IsClosed (K ∩ f ⁻¹' Iic (f b))
        rw [heq]
        exact hK.closed.inter hv
      · intro i z hz
        exact ⟨hK.invariant i hz.1, (hdec i z hz.1).trans hz.2⟩
    have haA : a ∈ A := hA.symm ▸ ha
    exact haA.2
  exact le_antisymm (hle hx hy) (hle hy hx)

end ExpectationGap.MinimalOrbit
