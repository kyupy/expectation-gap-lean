import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Conjugation is a linear isometric action on the dual of a C⋆-algebra.
The inverse inside pullback makes the action covariant. -/

noncomputable section

namespace ExpectationGap.UnitaryDualAction

variable {A : Type*} [CStarAlgebra A]

def inner (u : unitary A) : A ≃ₗᵢ[ℂ] A where
  toFun x := u.val * x * star u.val
  invFun x := star u.val * x * u.val
  left_inv x := by
    simp only [mul_assoc, ← mul_assoc (star u.val) u.val,
      Unitary.star_mul_self_of_mem u.property, one_mul, mul_one]
  right_inv x := by
    simp only [mul_assoc, ← mul_assoc u.val (star u.val),
      Unitary.mul_star_self_of_mem u.property, one_mul, mul_one]
  map_add' x y := by simp only [mul_add,add_mul]
  map_smul' c x := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  norm_map' x := by
    change ‖u.val * x * star u.val‖ = ‖x‖
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.property),
      CStarRing.norm_coe_unitary_mul]

@[simp] theorem inner_apply (u : unitary A) (x : A) :
    inner u x = u.val * x * star u.val := rfl

def dualAction (u : unitary A) : (A →L[ℂ] ℂ) →ₗᵢ[ℂ] (A →L[ℂ] ℂ) where
  toFun f := f.comp (inner (star u)).toContinuousLinearEquiv.toContinuousLinearMap
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv f (inner (star u))

@[simp] theorem dualAction_apply (u : unitary A) (f : A →L[ℂ] ℂ) (x : A) :
    dualAction u f x = f (star u.val * x * u.val) := by
  change f (star u.val * x * star (star u.val)) = _
  rw [star_star]

@[simp] theorem dualAction_one (f : A →L[ℂ] ℂ) :
    dualAction (1 : unitary A) f = f := by
  ext x
  simp

theorem dualAction_mul (u v : unitary A) (f : A →L[ℂ] ℂ) :
    dualAction (u*v) f = dualAction u (dualAction v f) := by
  ext x
  simp [star_mul,mul_assoc]

/-- Restriction to a conjugation-invariant coefficient subspace, viewed
over the reals for weak convexity and the fixed point argument. -/
def restrictReal (P : Submodule ℂ (A →L[ℂ] ℂ))
    (hP : ∀ u : unitary A, ∀ f ∈ P, dualAction u f ∈ P)
    (u : unitary A) : ↥P →ₗᵢ[ℝ] ↥P where
  toLinearMap := ((dualAction u).toLinearMap.restrict (hP u)).restrictScalars ℝ
  norm_map' f := (dualAction u).norm_map f.val

@[simp] theorem restrictReal_apply (P : Submodule ℂ (A →L[ℂ] ℂ))
    (hP : ∀ u : unitary A, ∀ f ∈ P, dualAction u f ∈ P)
    (u : unitary A) (f : P) :
    (restrictReal P hP u f).val = dualAction u f.val := rfl

theorem restrictReal_one (P : Submodule ℂ (A →L[ℂ] ℂ))
    (hP : ∀ u : unitary A, ∀ f ∈ P, dualAction u f ∈ P) (f : P) :
    restrictReal P hP 1 f = f := Subtype.ext (dualAction_one f.val)

theorem restrictReal_mul (P : Submodule ℂ (A →L[ℂ] ℂ))
    (hP : ∀ u : unitary A, ∀ f ∈ P, dualAction u f ∈ P)
    (u v : unitary A) (f : P) :
    restrictReal P hP (u*v) f = restrictReal P hP u (restrictReal P hP v f) :=
  Subtype.ext (dualAction_mul u v f.val)

end ExpectationGap.UnitaryDualAction
#print axioms ExpectationGap.UnitaryDualAction.dualAction_mul
#print axioms ExpectationGap.UnitaryDualAction.restrictReal_mul
