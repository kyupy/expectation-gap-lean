import OrdinaryStateLift

/-!
# The restricted envelope on the same representation space

For an embedding into a represented C⋆-algebra, the restricted bicommutant
is a concrete von Neumann subalgebra of the original concrete envelope,
on exactly the same Hilbert space. Faithfulness and the state-vector
property pass to this restriction. In particular this applies to the
actual universal GNS inclusion.
-/

noncomputable section
open Set
open scoped Pointwise

namespace ExpectationGap.UniversalRestrictionEnvelope

open ConcreteVectorState OrdinaryScalarExtension OrdinaryStateLift

variable {A B H : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (j : B →⋆ₐ[ℂ] A)

private def restrictedRepresentation : B →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  M.toStarSubalgebra.subtype.comp (π.comp j)

/-- The actual image algebra of the restricted representation. -/
def representedRestriction : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (restrictedRepresentation M π j).range

private def restrictedCommutant : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (representedRestriction M π j :
    Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    let S := representedRestriction M π j
    have hc : (StarSubalgebra.centralizer ℂ (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
        (S : Set (H →L[ℂ] H)).centralizer := by
      rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, union_self]
    change (StarSubalgebra.centralizer ℂ (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)).centralizer.centralizer =
      (StarSubalgebra.centralizer ℂ (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))
    rw [hc, Set.centralizer_centralizer_centralizer]

private theorem coe_restrictedCommutant :
    (restrictedCommutant M π j : Set (H →L[ℂ] H)) =
      (representedRestriction M π j : Set (H →L[ℂ] H)).centralizer := by
  change (StarSubalgebra.centralizer ℂ (representedRestriction M π j :
    Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) = _
  rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, union_self]

/-- The restricted concrete envelope acts on the very same Hilbert space. -/
def restrictedEnvelope : VonNeumannAlgebra H :=
  (restrictedCommutant M π j).commutant

theorem coe_restrictedEnvelope :
    (restrictedEnvelope M π j : Set (H →L[ℂ] H)) =
      (representedRestriction M π j : Set (H →L[ℂ] H)).centralizer.centralizer := by
  rw [restrictedEnvelope, VonNeumannAlgebra.coe_commutant, coe_restrictedCommutant]

/-- The restricted representation valued in its own concrete bicommutant. -/
def restrictedInclusion : B →⋆ₐ[ℂ] (restrictedEnvelope M π j).toStarSubalgebra :=
  (restrictedRepresentation M π j).codRestrict _ fun x => by
    change restrictedRepresentation M π j x ∈
      (restrictedEnvelope M π j : Set (H →L[ℂ] H))
    rw [coe_restrictedEnvelope]
    exact Set.subset_centralizer_centralizer (show restrictedRepresentation M π j x ∈
      representedRestriction M π j from ⟨x, rfl⟩)

@[simp] theorem restrictedInclusion_coe (x : B) :
    (restrictedInclusion M π j x).val = (π (j x)).val := rfl

theorem restrictedInclusion_injective (hπ : Function.Injective π) (hj : Function.Injective j) :
    Function.Injective (restrictedInclusion M π j) := by
  intro x y h
  apply hj
  apply hπ
  apply Subtype.ext
  have hv := congrArg (fun a : (restrictedEnvelope M π j).toStarSubalgebra => a.val) h
  simpa only [restrictedInclusion_coe] using hv

theorem restrictedEnvelope_le : restrictedEnvelope M π j ≤ M := by
  change (restrictedEnvelope M π j : Set (H →L[ℂ] H)) ⊆ (M : Set (H →L[ℂ] H))
  rw [coe_restrictedEnvelope, ← M.centralizer_centralizer]
  refine Set.centralizer_subset (Set.centralizer_subset ?_)
  rintro _ ⟨x, rfl⟩
  exact (π (j x)).property

/-- A unital concrete inclusion of the restricted envelope in the larger
algebra, with no identification of Hilbert spaces needed. -/
def envelopeInclusion : (restrictedEnvelope M π j).toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra :=
  StarSubalgebra.inclusion (restrictedEnvelope_le M π j)

@[simp] theorem envelopeInclusion_agrees (x : B) :
    envelopeInclusion M π j (restrictedInclusion M π j x) = π (j x) :=
  Subtype.ext (restrictedInclusion_coe M π j x)

theorem restrictedInclusion_realizesStates [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (hπ : RealizesStates M π) (hj : Function.Injective j) :
    RealizesStates (restrictedEnvelope M π j) (restrictedInclusion M π j) :=
  realizesStates_of_subrepresentation j hj M (restrictedEnvelope M π j)
    π (restrictedInclusion M π j) hπ (restrictedInclusion_coe M π j)

/-- Exact bounded Kaplansky adapter input for the restricted envelope. -/
theorem restrictedInclusion_bicommutant :
    Set.centralizer (Set.centralizer (range fun x : B => (restrictedInclusion M π j x).val)) =
      (restrictedEnvelope M π j : Set (H →L[ℂ] H)) :=
  (coe_restrictedEnvelope M π j).symm

end ExpectationGap.UniversalRestrictionEnvelope
