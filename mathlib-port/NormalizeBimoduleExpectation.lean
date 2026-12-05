import BimoduleCompletePositivity
import ExpectationGapStatement
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Normalizing a positive bimodule map

The value of a bimodule map at the unit belongs to the center of the
range. A positive scalar lower bound makes it invertible. Multiplying
by its positive central inverse gives a completely positive bimodule
retraction, in the precise sense of `ExpectationGap.Statement.IsExpectation`.
This module does not assert an additional topology or normality result.
-/

noncomputable section

namespace Candidate2Normalize

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]

/-- The unit value of a bimodule map commutes with the range algebra. -/
theorem unitValue_commute (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (p : P) : Commute (S 1) p := by
  have hl : S (j p) = p * S 1 := by simpa only [mul_one] using hL p 1
  have hr : S (j p) = S 1 * p := by simpa only [one_mul] using hR p 1
  exact hr.symm.trans hl

theorem unitValue_mem_center (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p) :
    S 1 ∈ Subalgebra.center ℂ P :=
  Subalgebra.mem_center_iff.mpr fun p ↦ (unitValue_commute j S hL hR p).eq.symm

theorem inv_unitValue_commute (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (u : Pˣ) (hu : (u : P) = S 1) (p : P) : Commute (↑u⁻¹ : P) p :=
  Commute.units_inv_left (hu ▸ unitValue_commute j S hL hR p)

theorem inv_unitValue_mem_center (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (u : Pˣ) (hu : (u : P) = S 1) : (↑u⁻¹ : P) ∈ Subalgebra.center ℂ P :=
  Subalgebra.mem_center_iff.mpr fun p ↦ (inv_unitValue_commute j S hL hR u hu p).eq.symm

/-- Left multiplication by the inverse of a given unit, composed with `S`. -/
def normalizeWithUnit (u : Pˣ) (S : A →L[ℂ] P) : A →L[ℂ] P :=
  (ContinuousLinearMap.mul ℂ P (↑u⁻¹ : P)).comp S

@[simp]
theorem normalizeWithUnit_apply (u : Pˣ) (S : A →L[ℂ] P) (x : A) :
    normalizeWithUnit u S x = (↑u⁻¹ : P) * S x := rfl

/-- Dividing by the unit value preserves bimodularity and makes the map
fix the range. This algebraic step does not require positivity. -/
theorem normalized_bimodule_retraction (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (u : Pˣ) (hu : (u : P) = S 1) :
    (∀ p, normalizeWithUnit u S (j p) = p) ∧
    (∀ p x, normalizeWithUnit u S (j p * x) = p * normalizeWithUnit u S x) ∧
    (∀ p x, normalizeWithUnit u S (x * j p) = normalizeWithUnit u S x * p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hp : S (j p) = S 1 * p := by simpa only [one_mul] using hR p 1
    rw [normalizeWithUnit_apply, hp, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  · intro p x
    simp only [normalizeWithUnit_apply, hL]
    rw [← mul_assoc, (inv_unitValue_commute j S hL hR u hu p).eq, mul_assoc]
  · intro p x
    simp only [normalizeWithUnit_apply, hR, mul_assoc]

variable [PartialOrder P] [StarOrderedRing P]

/-- A strictly positive scalar lower bound gives an actual unit. -/
theorem isUnit_of_positive_floor {c : ℝ} {z : P} (hc : 0 < c) (hz : algebraMap ℝ P c ≤ z) :
    IsUnit z :=
  CStarAlgebra.isUnit_of_le _ hz (isStrictlyPositive_algebraMap hc)

theorem inv_unitValue_nonneg (S : A →L[ℂ] P) (hS : 0 ≤ S 1)
    (u : Pˣ) (hu : (u : P) = S 1) : 0 ≤ (↑u⁻¹ : P) :=
  CFC.inv_nonneg_of_nonneg u (hu ▸ hS)

variable [PartialOrder A] [StarOrderedRing A]

/-- Normalizing by an invertible unit value preserves positivity because
the inverse is positive and commutes with every value of the map. -/
theorem normalizeWithUnit_nonneg (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hS : ∀ x, 0 ≤ x → 0 ≤ S x)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (u : Pˣ) (hu : (u : P) = S 1) {x : A} (hx : 0 ≤ x) :
    0 ≤ normalizeWithUnit u S x :=
  Commute.mul_nonneg (inv_unitValue_nonneg S (hS 1 zero_le_one) u hu) (hS x hx)
    (inv_unitValue_commute j S hL hR u hu (S x))

theorem normalizeWithUnit_isExpectation (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hS : ∀ x, 0 ≤ x → 0 ≤ S x)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (u : Pˣ) (hu : (u : P) = S 1) :
    ExpectationGap.Statement.IsExpectation j (normalizeWithUnit u S) := by
  obtain ⟨hfix, hL', hR'⟩ := normalized_bimodule_retraction j S hL hR u hu
  have hpos (x : A) (hx : 0 ≤ x) := normalizeWithUnit_nonneg j S hS hL hR u hu hx
  exact ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule j _ hpos hL' hR', hfix, hL', hR'⟩

/-- The normalization is available from the scalar lower bound alone. -/
theorem exists_expectation_of_positive_floor (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P)
    (hS : ∀ x, 0 ≤ x → 0 ≤ S x)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    {c : ℝ} (hc : 0 < c) (hfloor : algebraMap ℝ P c ≤ S 1) :
    ∃ E : A →L[ℂ] P, ExpectationGap.Statement.IsExpectation j E := by
  have hu := isUnit_of_positive_floor hc hfloor
  exact ⟨normalizeWithUnit hu.unit S,
    normalizeWithUnit_isExpectation j S hS hL hR hu.unit hu.unit_spec⟩

end Candidate2Normalize
