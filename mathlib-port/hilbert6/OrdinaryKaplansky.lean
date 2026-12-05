import OrdinaryScalarExtension
import NormalGNSKaplansky

/-!
# Bounded Kaplansky density in the ordinary scalar-extension interface

This adapter depends on the independently pinned ATLAS Kaplansky theorem
through `NormalGNSKaplansky`. The ordinary extension modules themselves
remain independent of ATLAS. The conclusion uses exactly the WOT topology
and the bounded-ball closure of `WOTBallDense`.
-/

noncomputable section
open Set

namespace ExpectationGap.OrdinaryKaplansky

open ConcreteVectorState OrdinaryScalarExtension

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra

/-- The actual represented bicommutant supplies the bounded density premise
via the pinned Kaplansky theorem. This also applies to the restricted
representation of a unital subalgebra in the universal Hilbert space. -/
theorem wotBallDense_of_bicommutant (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π)
    (hB : Set.centralizer (Set.centralizer (range fun a : A => (π a).val)) =
      (M : Set (H →L[ℂ] H))) : WOTBallDense M π := by
  intro Y hY
  let π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype.comp π
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := π₀.range
  let Yw := normToWOT M Y
  have hB' : Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) = M := hB
  have hYmem : Yw.val.toCLM ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
    rw [hB']
    exact Y.property
  have hcl := Candidate2NormalGNS.bounded_bicommutant_density S Yw.val hYmem
  apply closure_subtype.mpr
  refine closure_mono ?_ hcl
  rintro T ⟨⟨a, haEq⟩, hT⟩
  have he : (π a).val = T.toCLM := haEq
  have ha : ‖a‖ ≤ 1 := by
    rw [← NonUnitalStarAlgHom.norm_map π hπ a]
    change ‖(π a).val‖ ≤ 1
    rw [he]
    exact hT.trans hY
  have hwo : (normToWOT M (π a)).val = T := ContinuousLinearMapWOT.toCLM_injective he
  exact ⟨normToWOT M (π a), ⟨⟨a, ha⟩, rfl⟩, hwo⟩

end ExpectationGap.OrdinaryKaplansky
