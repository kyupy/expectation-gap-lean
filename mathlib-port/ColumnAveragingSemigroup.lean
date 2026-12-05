import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Fintype.BigOperators

/-! The finite-column action used for one-sided module averaging.
These are algebraic identities of continuous maps; they do not assert a
complete bound, normality, or an averaging limit. -/

open scoped BigOperators CStarAlgebra

namespace ExpectationGap.ColumnAveraging

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A finite column is normalized if it has squared column norm operator equal to one. -/
def IsNormalized (a : ι → P) : Prop :=
  ∑ i, star (a i) * a i = 1

/-- In the composite R_b ∘ R_a, first components index a and second components index b. -/
def composeColumns (a : ι → P) (b : κ → P) (ij : ι × κ) : P :=
  a ij.1 * b ij.2

/-- Normalization persists under semigroup multiplication of columns. -/
theorem IsNormalized.compose {a : ι → P} {b : κ → P}
    (ha : IsNormalized a) (hb : IsNormalized b) :
    IsNormalized (composeColumns a b) := by
  change (∑ ij : ι × κ, star (a ij.1 * b ij.2) * (a ij.1 * b ij.2)) = 1
  rw [Fintype.sum_prod_type_right]
  change (∑ i, star (a i) * a i) = 1 at ha
  change (∑ j, star (b j) * b j) = 1 at hb
  rw [← hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (∑ i, star (a i * b j) * (a i * b j)) =
        ∑ i, star (b j) * ((star (a i) * a i) * b j) := by
      simp only [star_mul, mul_assoc]
    _ = star (b j) * b j := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ha, one_mul]

/-- Right multiplication as a continuous complex-linear map. -/
private noncomputable def rightMul (p : A) : A →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A).flip p

/-- Finite right column averaging along a unital star homomorphism.
For the inclusion P ⊂ A, the formula is Σᵢ T(x aᵢ*) aᵢ. -/
noncomputable def rightAverage (j : P →⋆ₐ[ℂ] A) (a : ι → P) (T : A →L[ℂ] P) :
    A →L[ℂ] P :=
  ∑ i, (rightMul (a i)).comp (T.comp (rightMul (j (star (a i)))))

@[simp] theorem rightAverage_apply (j : P →⋆ₐ[ℂ] A) (a : ι → P)
    (T : A →L[ℂ] P) (x : A) :
    rightAverage j a T x = ∑ i, T (x * j (star (a i))) * a i := by
  simp [rightAverage, rightMul]

/-- The exact action composition. No normalization or commutation is needed for the equality. -/
theorem rightAverage_compose (j : P →⋆ₐ[ℂ] A) (a : ι → P) (b : κ → P)
    (T : A →L[ℂ] P) :
    rightAverage j b (rightAverage j a T) = rightAverage j (composeColumns a b) T := by
  ext x
  simp only [rightAverage_apply, composeColumns, Fintype.sum_prod_type_right, Finset.sum_mul,
    star_mul, map_mul, mul_assoc]

/-- Normalized columns fix every right module map, even when the ambient algebra is larger. -/
theorem rightAverage_eq_self_of_module (j : P →⋆ₐ[ℂ] A) {a : ι → P}
    (ha : IsNormalized a) (T : A →L[ℂ] P)
    (hT : ∀ (x : A) (p : P), T (x * j p) = T x * p) :
    rightAverage j a T = T := by
  ext x
  change (∑ i, star (a i) * a i) = 1 at ha
  simp only [rightAverage_apply, hT, mul_assoc, ← Finset.mul_sum, ha, mul_one]

/-- The one-entry column (1) is the identity action. -/
@[simp] theorem rightAverage_one (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) :
    rightAverage j (fun _ : Unit => (1 : P)) T = T := by
  ext x
  simp

end ExpectationGap.ColumnAveraging
