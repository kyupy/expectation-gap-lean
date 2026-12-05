import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
Exact definitions of the two defects and the conditional-expectation
endpoint statement. The proof is not in these definitions; the entry
module ExpectationGapTheorem specifies the normal and ordinary proofs.
-/

noncomputable section
open scoped CStarAlgebra

namespace ExpectationGap.Statement

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]

/-- The canonical bounded inclusion associated to a unital star embedding. -/
def boundedInclusion (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j) : P →L[ℂ] A :=
  j.toAlgHom.toLinearMap.mkContinuous 1 fun x => by
    change ‖j x‖ ≤ 1 * ‖x‖
    rw [one_mul, NonUnitalStarAlgHom.norm_map j hj x]

/-- Operator-norm defect on the range, as opposed to the size of the tester. -/
def opDefect (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P) : ℝ :=
  ‖T.comp (boundedInclusion j hj) - ContinuousLinearMap.id ℂ P‖

/-- A separate version tests only selfadjoint unitaries in the range. -/
def symDefect (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) : ℝ :=
  sSup {r : ℝ | ∃ u : P, star u = u ∧ u * u = 1 ∧ r = ‖T (j u) - u‖}

/-- An ordinary tester has no positivity assumption. -/
def boundedUnital (T : A →L[ℂ] P) : Prop := T 1 = 1

section Ordered

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder P] [StarOrderedRing P]

/-- A bounded CP bimodule retraction. It is unital since it fixes j(1).
No faithfulness condition is imposed. The associated projection is j ∘ E. -/
def IsExpectation (j : P →⋆ₐ[ℂ] A) (E : A →L[ℂ] P) : Prop :=
  (∃ Ecp : A →CP P, Ecp.toLinearMap = E.toLinearMap) ∧
  (∀ p, E (j p) = p) ∧
  (∀ p x, E (j p * x) = p * E x) ∧
  (∀ p x, E (x * j p) = E x * p)

/-- A statement schema for the attained minimum of the admissible tester defects.
The ordinary version takes `admissible = fun _ => True`. The normal
version must instantiate it by genuine ultraweak continuity on both
concrete algebras; this schema alone is not a normal theorem. -/
def HasDichotomy (j : P →⋆ₐ[ℂ] A)
    (defect : (A →L[ℂ] P) → ℝ) (admissible : (A →L[ℂ] P) → Prop) : Prop :=
  let defects := {r : ℝ | ∃ T : A →L[ℂ] P, boundedUnital T ∧ admissible T ∧ r = defect T}
  let hasE := ∃ E : A →L[ℂ] P, IsExpectation j E ∧ admissible E
  (hasE → IsLeast defects 0) ∧ (¬hasE → IsLeast defects 2)

end Ordered
end ExpectationGap.Statement
