import UniversalStateGNS
import UniversalRestrictionEnvelope
import OrdinaryKaplansky
import OrdinaryNormalQuotient

/-!
# The full concrete universal-envelope package for ordinary transfer

The all-states GNS representation and the bicommutant of its restriction to
the subalgebra act on the same Hilbert space. The ATLAS adapter supplies
both bounded WOT density statements; the state-vector realizations and
faithfulness are proved in the core modules. The package produces a normal
surjective quotient onto the original concrete von Neumann subalgebra.
It contains no defect transfer or corner conclusion.
-/

noncomputable section
open Set
open scoped Topology

namespace ExpectationGap.OrdinaryUniversalEnvelope

open ConcreteVectorState OrdinaryScalarExtension OrdinaryKaplansky OrdinaryNormalQuotient
open UniversalStateGNS UniversalRestrictionEnvelope

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B]

/-- The enveloping algebra of the full source in the universal representation. -/
abbrev outer (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  envelope A

/-- The represented copy of the full source. -/
abbrev outerRep (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  inclusion A

/-- The enveloping algebra of the subalgebra, acting on the same Hilbert space. -/
abbrev inner (j : B →⋆ₐ[ℂ] A) :=
  restrictedEnvelope (outer A) (outerRep A) j

/-- The represented copy of the subalgebra in its bicommutant. -/
abbrev innerRep (j : B →⋆ₐ[ℂ] A) :=
  restrictedInclusion (outer A) (outerRep A) j

/-- The concrete inclusion of the two enveloping algebras. -/
abbrev innerToOuter (j : B →⋆ₐ[ℂ] A) :=
  envelopeInclusion (outer A) (outerRep A) j

set_option maxHeartbeats 600000 in
theorem outerWOTBallDense (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    WOTBallDense (outer A) (outerRep A) :=
  wotBallDense_of_bicommutant (outer A) (outerRep A) (inclusion_injective A)
    (coe_envelope A).symm

set_option maxHeartbeats 600000 in
theorem innerWOTBallDense (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    WOTBallDense (inner j) (innerRep j) :=
  wotBallDense_of_bicommutant (inner j) (innerRep j)
    (restrictedInclusion_injective (outer A) (outerRep A) j (inclusion_injective A) hj)
    (restrictedInclusion_bicommutant (outer A) (outerRep A) j)

theorem outerRealizesStates (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    RealizesStates (outer A) (outerRep A) :=
  inclusion_realizesStates A

theorem innerRealizesStates [PartialOrder B] [StarOrderedRing B]
    (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    RealizesStates (inner j) (innerRep j) :=
  restrictedInclusion_realizesStates (outer A) (outerRep A) j (outerRealizesStates A) hj

set_option maxHeartbeats 1800000 in
/-- The two faithful representations, two bounded density statements, and
two state-vector statements, with the actual commuting inclusion square. -/
structure TransferData [PartialOrder B] [StarOrderedRing B] (j : B →⋆ₐ[ℂ] A) : Prop where
  inner_le : inner j ≤ outer A
  outer_injective : Function.Injective (outerRep A)
  inner_injective : Function.Injective (innerRep j)
  inclusion_square : ∀ x, innerToOuter j (innerRep j x) = outerRep A (j x)
  outer_density : WOTBallDense (outer A) (outerRep A)
  inner_density : WOTBallDense (inner j) (innerRep j)
  outer_states : RealizesStates (outer A) (outerRep A)
  inner_states : RealizesStates (inner j) (innerRep j)

set_option maxHeartbeats 1800000 in
theorem transferData [PartialOrder B] [StarOrderedRing B] (j : B →⋆ₐ[ℂ] A)
    (hj : Function.Injective j) : TransferData j :=
  ⟨restrictedEnvelope_le (outer A) (outerRep A) j, inclusion_injective A,
    restrictedInclusion_injective (outer A) (outerRep A) j (inclusion_injective A) hj,
    envelopeInclusion_agrees (outer A) (outerRep A) j,
    outerWOTBallDense A, innerWOTBallDense j hj, outerRealizesStates A, innerRealizesStates j hj⟩

section Quotient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

set_option maxHeartbeats 1000000 in
/-- The identity of the original concrete von Neumann subalgebra extends to a
normal unital surjective star homomorphism from its universal restricted envelope. -/
theorem exists_normal_quotient_from_universal (P : VonNeumannAlgebra H)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    ∃ ρ : (inner j).toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra,
      (∀ x : P.toStarSubalgebra, ρ (innerRep j x) = x) ∧ Function.Surjective ρ ∧
      Continuous[ultraweakTopology (inner j), ultraweakTopology P]
        (fun T : WOTCarrier (inner j) => normToWOT P (ρ (wotToNorm (inner j) T))) := by
  have hd : TransferData j := transferData j hj
  exact exists_normal_star_quotient (inner j) P (innerRep j) hd.inner_injective
    hd.inner_density hd.inner_states

end Quotient

end ExpectationGap.OrdinaryUniversalEnvelope
