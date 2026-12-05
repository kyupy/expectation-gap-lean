import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hermitian symmetrization of bounded complex-linear testers

The conjugation used here is pointwise star on both algebras, not a
Hilbert-space adjoint. Its fixed points are the star-preserving maps.
No positivity or ultraweak continuity of the tester is assumed.
-/

noncomputable section

namespace Candidate2Hermitian

variable {A P B : Type*} [CStarAlgebra A] [CStarAlgebra P] [CStarAlgebra B]

/-- The two conjugate-linear star operations make this a complex-linear map. -/
def starConjugate (T : A →L[ℂ] P) : A →L[ℂ] P :=
  (starL ℂ : P ≃L⋆[ℂ] P).toContinuousLinearMap.comp
    (T.comp (starL ℂ : A ≃L⋆[ℂ] A).toContinuousLinearMap)

@[simp] theorem starConjugate_apply (T : A →L[ℂ] P) (x : A) :
    starConjugate T x = star (T (star x)) := rfl

@[simp] theorem starConjugate_involution (T : A →L[ℂ] P) :
    starConjugate (starConjugate T) = T := by ext x; simp

private theorem norm_starConjugate_le (T : A →L[ℂ] P) : ‖starConjugate T‖ ≤ ‖T‖ :=
  (starConjugate T).opNorm_le_bound (norm_nonneg T) fun x => by
    simpa only [starConjugate_apply, norm_star] using T.le_opNorm (star x)

@[simp] theorem norm_starConjugate (T : A →L[ℂ] P) : ‖starConjugate T‖ = ‖T‖ :=
  le_antisymm (norm_starConjugate_le T) (by
    simpa only [starConjugate_involution] using norm_starConjugate_le (starConjugate T))

/-- The Hermitian part of a continuous complex-linear tester. -/
def hermitianPart (T : A →L[ℂ] P) : A →L[ℂ] P :=
  (2 : ℂ)⁻¹ • (T + starConjugate T)

theorem hermitianPart_apply (T : A →L[ℂ] P) (x : A) :
    hermitianPart T x = (2 : ℂ)⁻¹ • (T x + star (T (star x))) := rfl

private theorem half_double {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) :
    (2 : ℂ)⁻¹ • (v + v) = v := by
  rw [← two_smul ℂ v, ← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem hermitianPart_map_star (T : A →L[ℂ] P) (x : A) :
    hermitianPart T (star x) = star (hermitianPart T x) := by
  simp [hermitianPart_apply, star_smul, add_comm]

theorem hermitianPart_selfAdjoint (T : A →L[ℂ] P) {x : A} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (hermitianPart T x) := by
  change star (hermitianPart T x) = hermitianPart T x
  rw [← hermitianPart_map_star, hx.star_eq]

theorem hermitianPart_unital (T : A →L[ℂ] P) (hT : T 1 = 1) :
    hermitianPart T 1 = 1 := by
  simp only [hermitianPart_apply, star_one, hT, half_double]

theorem hermitianPart_eq_of_map_star (T : A →L[ℂ] P)
    (hT : ∀ x, T (star x) = star (T x)) : hermitianPart T = T := by
  ext x
  simp only [hermitianPart_apply, hT, star_star, half_double]

@[simp] theorem hermitianPart_id :
    hermitianPart (ContinuousLinearMap.id ℂ P) = ContinuousLinearMap.id ℂ P :=
  hermitianPart_eq_of_map_star _ fun _ => rfl

@[simp] theorem hermitianPart_idempotent (T : A →L[ℂ] P) :
    hermitianPart (hermitianPart T) = hermitianPart T :=
  hermitianPart_eq_of_map_star _ (hermitianPart_map_star T)

private theorem norm_half_add_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (v w : V) (h : ‖w‖ = ‖v‖) : ‖(2 : ℂ)⁻¹ • (v + w)‖ ≤ ‖v‖ := by
  rw [norm_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  have hh := norm_add_le v w
  rw [h] at hh
  linarith

theorem norm_hermitianPart_le (T : A →L[ℂ] P) : ‖hermitianPart T‖ ≤ ‖T‖ :=
  norm_half_add_le _ _ (norm_starConjugate T)

theorem hermitianPart_sub (S T : A →L[ℂ] P) :
    hermitianPart (S - T) = hermitianPart S - hermitianPart T := by
  ext x
  simp only [hermitianPart_apply, sub_apply, star_sub, ← smul_sub]
  congr 1
  abel

/-- Symmetrization is distance nonincreasing in operator norm. -/
theorem norm_hermitianPart_sub_le (S T : A →L[ℂ] P) :
    ‖hermitianPart S - hermitianPart T‖ ≤ ‖S - T‖ := by
  rw [← hermitianPart_sub]
  exact norm_hermitianPart_le _

theorem opDefect_le (T : P →L[ℂ] P) :
    ‖hermitianPart T - ContinuousLinearMap.id ℂ P‖ ≤ ‖T - ContinuousLinearMap.id ℂ P‖ := by
  simpa only [hermitianPart_id] using norm_hermitianPart_sub_le T (ContinuousLinearMap.id ℂ P)

/-- Symmetrize before or after restricting along a star-preserving map. -/
theorem hermitianPart_comp (T : A →L[ℂ] P) (j : B →L[ℂ] A)
    (hj : ∀ x, j (star x) = star (j x)) :
    (hermitianPart T).comp j = hermitianPart (T.comp j) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, hermitianPart_apply, hj]

/-- The defect of a tester on a star-preserving inclusion never increases. -/
theorem restriction_opDefect_le (T : A →L[ℂ] P) (j : P →L[ℂ] A)
    (hj : ∀ x, j (star x) = star (j x)) :
    ‖(hermitianPart T).comp j - ContinuousLinearMap.id ℂ P‖ ≤
      ‖T.comp j - ContinuousLinearMap.id ℂ P‖ := by
  rw [hermitianPart_comp T j hj]
  exact opDefect_le _

/-- Pointwise version for testing selfadjoint elements only. In particular this
applies at every symmetry of the range; it does not assume a bound on all inputs. -/
theorem selfAdjoint_test_le (T : A →L[ℂ] P) {a : A} {b : P}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    ‖hermitianPart T a - b‖ ≤ ‖T a - b‖ := by
  have heq : hermitianPart T a - b =
      (2 : ℂ)⁻¹ • ((T a - b) + star (T a - b)) := by
    rw [hermitianPart_apply, ha.star_eq, star_sub, hb.star_eq]
    conv_lhs => rhs; rw [← half_double b]
    rw [← smul_sub]
    congr 1
    abel
  rw [heq]
  exact norm_half_add_le _ _ (norm_star _)

end Candidate2Hermitian
