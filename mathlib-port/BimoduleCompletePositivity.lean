import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive bimodule maps are completely positive

We test the amplified map against conjugated diagonal entries. If a
self-adjoint matrix passes all such tests, conjugating by its own negative
part shows that the negative part has zero cube. The argument requires
neither a representation theorem nor a nonempty matrix index type.
-/

open scoped BigOperators CStarAlgebra
noncomputable section

namespace Candidate2BimoduleCP

abbrev Mat (n A : Type*) := CStarMatrix n n A

private theorem exists_star_factor {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {x : B} (hx : 0 ≤ x) : ∃ z : B, x = star z * z :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

-- Form the functional calculus over an abstract C*-algebra, so the result
-- does not depend on the specific real scalar instances for CStarMatrix.
private theorem nonneg_of_cube_test {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {y : B} (hy : IsSelfAdjoint y)
    (htest : ∀ z : B, 0 ≤ z ^ 3 → star z * y * z = -(z ^ 3) → z ^ 3 = 0) :
    0 ≤ y := by
  let z : B := y⁻
  have hz0 : 0 ≤ z := CFC.negPart_nonneg y
  have hzsa := IsSelfAdjoint.of_nonneg hz0
  have hneg : star z * y * z = -(z ^ 3) := calc
    _ = z * (y⁺ - y⁻) * z := by rw [hzsa.star_eq, CFC.posPart_sub_negPart y hy]
    _ = _ := by simp [z, mul_sub, pow_succ]
  have hcube := htest z (CStarAlgebra.pow_nonneg z 3 hz0) hneg
  have hsq : z ^ 2 = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_pow, hzsa.star_eq, ← pow_add]
    change z ^ (3 + 1) = 0
    rw [pow_succ, hcube, zero_mul]
  apply (CFC.negPart_eq_zero_iff y hy).mp
  change z = 0
  apply star_mul_self_eq_zero.mp
  simpa only [hzsa.star_eq, pow_two] using hsq

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n]

/-- A positive matrix has positive diagonal entries in the coefficient algebra. -/
theorem diagonal_nonneg_of_nonneg [DecidableEq n] {X : Mat n A} (hX : 0 ≤ X) (i : n) :
    0 ≤ X i i := by
  obtain ⟨Z, rfl⟩ := exists_star_factor hX
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
  exact Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

/-- A positive matrix with identically zero diagonal is zero. -/
theorem eq_zero_of_nonneg_of_diag_eq_zero [DecidableEq n] {X : Mat n A} (hX : 0 ≤ X)
    (hdiag : ∀ i, X i i = 0) : X = 0 := by
  obtain ⟨Z, rfl⟩ := exists_star_factor hX
  have hentry (i j : n) : Z i j = 0 := by
    have hsum : ∑ k : n, star (Z k j) * Z k j = 0 := by
      simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply] using hdiag j
    exact star_mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) ↦
        star_mul_self_nonneg (Z k j))).mp hsum i (Finset.mem_univ i))
  have hZ : Z = 0 := CStarMatrix.ext hentry
  rw [hZ, star_zero, zero_mul]

/-- Nonnegativity of every conjugated diagonal detects order positivity of a
self-adjoint matrix. The proof stays in the actual C*-matrix algebra. -/
theorem nonneg_of_conjugated_diagonal [DecidableEq n] {Y : Mat n A}
    (hY : IsSelfAdjoint Y) (hdiag : ∀ (Z : Mat n A) (i : n), 0 ≤ (star Z * Y * Z) i i) :
    0 ≤ Y := by
  apply nonneg_of_cube_test hY
  intro Z hZcube0 hneg
  apply eq_zero_of_nonneg_of_diag_eq_zero hZcube0
  intro i
  have h := hdiag Z i
  rw [hneg, CStarMatrix.neg_apply, neg_nonneg] at h
  exact le_antisymm h (diagonal_nonneg_of_nonneg hZcube0 i)

variable {P : Type*} [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder P] [StarOrderedRing P] in
/-- Bimodularity passes through the entrywise map on matrices. -/
theorem map_bimodule_sandwich (j : P →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] P)
    (hL : ∀ p x, E (j p * x) = p * E x) (hR : ∀ p x, E (x * j p) = E x * p)
    (U V : Mat n P) (X : Mat n A) :
    ((U.map j) * X * (V.map j)).map E = U * X.map E * V := by
  ext i k
  simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, Finset.sum_mul, map_sum, hR, hL]

/-- Every finite amplification of a positive bimodule map is positive. -/
theorem bimodule_map_nonneg [DecidableEq n] (j : P →⋆ₐ[ℂ] A) (E : A →ₚ[ℂ] P)
    (hL : ∀ p x, E (j p * x) = p * E x) (hR : ∀ p x, E (x * j p) = E x * p)
    (X : Mat n A) (hX : 0 ≤ X) :
    0 ≤ X.map E := by
  have hXsa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg hX
  apply nonneg_of_conjugated_diagonal
  · change star (X.map E) = X.map E
    ext i k
    simp only [CStarMatrix.star_apply, CStarMatrix.map_apply, ← map_star]
    rw [CStarMatrix.star_apply_of_isSelfAdjoint hXsa]
  · intro Z i
    have hstar : star (Z.map j) = (star Z).map j := by
      ext i k
      simp only [CStarMatrix.star_apply, CStarMatrix.map_apply, map_star]
    have hk : 0 ≤ star (Z.map j) * X * (Z.map j) := star_left_conjugate_nonneg hX _
    have hc := E.map_nonneg (diagonal_nonneg_of_nonneg hk i)
    change 0 ≤ ((star (Z.map j) * X * (Z.map j)).map E.toLinearMap) i i at hc
    rw [hstar, map_bimodule_sandwich j E.toLinearMap hL hR] at hc
    exact hc

/-- Bundle a positive bimodule map as a completely positive map. -/
def bimoduleCP (j : P →⋆ₐ[ℂ] A) (E : A →ₚ[ℂ] P)
    (hL : ∀ p x, E (j p * x) = p * E x) (hR : ∀ p x, E (x * j p) = E x * p) : A →CP P where
  toLinearMap := E.toLinearMap
  map_cstarMatrix_nonneg' _ X hX := bimodule_map_nonneg j E hL hR X hX

/-- Continuous-linear version with exactly the same underlying map. -/
theorem exists_cp_of_positive_bimodule (j : P →⋆ₐ[ℂ] A) (E : A →L[ℂ] P)
    (hE : ∀ x, 0 ≤ x → 0 ≤ E x)
    (hL : ∀ p x, E (j p * x) = p * E x) (hR : ∀ p x, E (x * j p) = E x * p) :
    ∃ F : A →CP P, F.toLinearMap = E.toLinearMap := by
  have hm : Monotone E := by
    intro x y h
    exact sub_nonneg.mp (by rw [← map_sub]; exact hE _ (sub_nonneg.mpr h))
  let Epos : A →ₚ[ℂ] P := { E.toLinearMap with monotone' := hm }
  exact ⟨bimoduleCP j Epos hL hR, rfl⟩

end Candidate2BimoduleCP
