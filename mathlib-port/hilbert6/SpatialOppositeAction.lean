import SpatialCornerNormality
import TracialGNSBimodule

/-!
# The canonical opposite matrix action of a modular conjugation

Apply the antiunitary coordinatewise to the left matrix adjoint.
This gives a genuine complex-linear starred action of the opposite
algebra. Its matrix entries, including the corner anchor, are the
adjoint-transposed entries conjugated by the original antiunitary.
-/

noncomputable section

open scoped Classical InnerProductSpace

namespace Candidate2SpatialRight

open Candidate2Induced Candidate2SpatialCut Candidate2SingleAxisAction
open Candidate2TracialGNS (antiunitary_inner)

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem memFamily_iff (v : I → H) :
    Memℓp v 2 ↔ Summable fun i => ‖v i‖ ^ (2 : ℕ) := by
  simpa [Real.rpow_natCast] using
    (memℓp_gen_iff (f := v) (p := 2) (by norm_num))

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem norm_sq_family (v : Family I H) :
    ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ (2 : ℕ) := by
  simpa [Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

/-- An antiunitary acts by the same rule on every coordinate of ℓ². -/
def familyAntiunitary (J : H ≃ₗᵢ⋆[ℂ] H) : Family I H ≃ₗᵢ⋆[ℂ] Family I H where
  toFun x := ⟨fun i => J (x i), (memFamily_iff _).mpr
    (by simpa only [J.norm_map] using (memFamily_iff _).mp x.property)⟩
  invFun x := ⟨fun i => J.symm (x i), (memFamily_iff _).mpr
    (by simpa only [J.symm.norm_map] using (memFamily_iff _).mp x.property)⟩
  left_inv x := by ext i; exact J.symm_apply_apply (x i)
  right_inv x := by ext i; exact J.apply_symm_apply (x i)
  map_add' x y := by ext i; exact map_add J (x i) (y i)
  map_smul' c x := by ext i; exact J.map_smulₛₗ c (x i)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_family, norm_sq_family]
    exact tsum_congr fun i => congrArg (· ^ (2 : ℕ)) (J.norm_map (x i))

omit [CompleteSpace H] in
@[simp] theorem familyAntiunitary_apply (J : H ≃ₗᵢ⋆[ℂ] H) (x : Family I H) (i : I) :
    familyAntiunitary J x i = J (x i) := rfl

omit [CompleteSpace H] in
theorem familyAntiunitary_involution (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    Function.Involutive (familyAntiunitary (I := I) J) := by
  intro x
  ext i
  exact hJ (x i)

omit [CompleteSpace H] in
theorem familyAntiunitary_single (J : H ≃ₗᵢ⋆[ℂ] H) (i : I) (x : H) :
    familyAntiunitary J (lp.single 2 i x) = lp.single 2 i (J x) := by
  ext j
  change J (lp.single (E := fun _ : I => H) 2 i x j) =
    lp.single (E := fun _ : I => H) 2 i (J x) j
  by_cases h : j = i
  · subst j; simp only [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

/-- Conjugating an operator on both sides by an antiunitary is
linear in the vector; when the antiunitary is an involution this is
the usual modular conjugation of a bounded operator. -/
def antiunitaryConj (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (((J.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).comp T).comp
    (J.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H))

omit [CompleteSpace H] in
@[simp] theorem antiunitaryConj_apply (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) (x : H) :
    antiunitaryConj J T x = J (T (J x)) := rfl

theorem antiunitaryConj_star (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (T : H →L[ℂ] H) :
    antiunitaryConj J (star T) = star (antiunitaryConj J T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (antiunitaryConj J T), ContinuousLinearMap.adjoint_inner_right]
  change ⟪y, J ((star T) (J x))⟫_ℂ = ⟪J (T (J y)), x⟫_ℂ
  have h₁ := antiunitary_inner J (J y) ((star T) (J x))
  have h₂ := antiunitary_inner J (T (J y)) (J x)
  rw [hJ] at h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem antiunitaryConj_isStarProjection (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : Function.Involutive J) {T : H →L[ℂ] H} (hT : IsStarProjection T) :
    IsStarProjection (antiunitaryConj J T) := by
  constructor
  · change antiunitaryConj J T * antiunitaryConj J T = antiunitaryConj J T
    apply ContinuousLinearMap.ext
    intro x
    change J (T (J (J (T (J x))))) = J (T (J x))
    rw [hJ]
    exact congrArg J (congrArg (fun A : H →L[ℂ] H => A (J x)) hT.isIdempotentElem.eq)
  · change star (antiunitaryConj J T) = antiunitaryConj J T
    rw [← antiunitaryConj_star J hJ, hT.isSelfAdjoint.star_eq]

omit [CompleteSpace H] in
theorem norm_antiunitaryConj_le (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    ‖antiunitaryConj J T‖ ≤ ‖T‖ := by
  apply (antiunitaryConj J T).opNorm_le_bound (norm_nonneg _)
  intro x
  simpa only [antiunitaryConj_apply, J.norm_map] using T.le_opNorm (J x)

theorem inner_antiunitaryConj_star
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (T : H →L[ℂ] H) (x y : H) :
    ⟪y, antiunitaryConj J (star T) x⟫_ℂ = ⟪J x,T (J y)⟫_ℂ := by
  change ⟪y, J ((star T) (J x))⟫_ℂ = _
  have hh := antiunitary_inner J (J y) ((star T) (J x))
  rw [hJ] at hh
  rw [hh, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The antiunitary conjugate of the adjoint is a genuine nonunital
complex starred representation of the opposite algebra. -/
def oppositeAction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Aᵐᵒᵖ →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun a := antiunitaryConj J (star (F (MulOpposite.unop a)))
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [MulOpposite.unop_zero, map_zero, star_zero, antiunitaryConj_apply, zero_apply]
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [MulOpposite.unop_add, map_add, star_add, antiunitaryConj_apply, add_apply]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [MulOpposite.unop_smul, map_smul, star_smul, antiunitaryConj_apply,
      smul_apply, J.map_smulₛₗ, starRingEnd_apply, star_star]
    rfl
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [MulOpposite.unop_mul, map_mul, star_mul]
    change J ((star (F (MulOpposite.unop a))) ((star (F (MulOpposite.unop b))) (J x))) =
      J ((star (F (MulOpposite.unop a))) (J (J ((star (F (MulOpposite.unop b))) (J x)))))
    rw [hJ]
  map_star' a := by
    change antiunitaryConj J (star (F (star (MulOpposite.unop a)))) =
      star (antiunitaryConj J (star (F (MulOpposite.unop a))))
    rw [map_star, antiunitaryConj_star J hJ]

/-- Reading the generic opposite action returns the modularly conjugated
adjoint of the original represented operator. -/
theorem oppositeAction_apply (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    oppositeAction J hJ F (MulOpposite.op a) = antiunitaryConj J (star (F a)) := rfl

/-- Apply the opposite action on the entire one-axis Hilbert sum. -/
def oppositeMatrixAction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H)) :
    Aᵐᵒᵖ →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H) :=
  oppositeAction (familyAntiunitary J) (familyAntiunitary_involution J hJ) F

omit [CompleteSpace H] in
theorem block_antiunitaryConj_family (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : Family I H →L[ℂ] Family I H) (i j : I) :
    block (antiunitaryConj (familyAntiunitary J) T) i j =
      antiunitaryConj J (block T i j) := by
  apply ContinuousLinearMap.ext
  intro x
  change J (T (familyAntiunitary J (lp.single (E := fun _ : I => H) 2 j x)) i) =
    J (T (lp.single (E := fun _ : I => H) 2 j (J x)) i)
  rw [familyAntiunitary_single]

theorem block_oppositeMatrixAction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H)) (a : A) (i j : I) :
    block (oppositeMatrixAction J hJ F (MulOpposite.op a)) i j =
      antiunitaryConj J (star (block (F a) j i)) := by
  change block (antiunitaryConj (familyAntiunitary J) (star (F a))) i j = _
  rw [block_antiunitaryConj_family, block_star]

theorem norm_oppositeMatrixAction_le
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H)) (a : A) :
    ‖oppositeMatrixAction J hJ F (MulOpposite.op a)‖ ≤ ‖F a‖ :=
  (norm_antiunitaryConj_le (familyAntiunitary J) _).trans_eq (norm_star _)

/-- The right axis, pulled back to the original algebra by op, preserves
the WOT continuity of the left axis. -/
theorem continuous_oppositeMatrixAction_wot {D : Type*} [TopologicalSpace D]
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H)) (u : D → A)
    (hu : Continuous fun d => ContinuousLinearMapWOT.ofCLM (F (u d))) :
    Continuous fun d =>
      ContinuousLinearMapWOT.ofCLM (oppositeMatrixAction J hJ F (MulOpposite.op (u d))) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  change Continuous fun d => ⟪y, antiunitaryConj (familyAntiunitary J) (star (F (u d))) x⟫_ℂ
  simp only [inner_antiunitaryConj_star _ (familyAntiunitary_involution J hJ)]
  exact ContinuousLinearMapWOT.continuous_inner_apply hu (familyAntiunitary J y) (familyAntiunitary J x)

variable {P : Type*} [Ring P] [StarRing P] [Algebra ℂ P]

/-- If the single-axis entries lie in the represented corner, Tomita's
commutation certificate implies block-by-block commutation with the
induced opposite action. -/
theorem commute_blocks_oppositeMatrixAction
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (π : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (π a) (antiunitaryConj J (star (π b))))
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (hblock : ∀ a i j, block (F a) i j ∈ Set.range π)
    (a : A) (b : Aᵐᵒᵖ) (i k j l : I) :
    Commute (block (F a) i k) (block (oppositeMatrixAction J hJ F b) j l) := by
  obtain ⟨x, hx⟩ := hblock a i k
  obtain ⟨y, hy⟩ := hblock (MulOpposite.unop b) l j
  rw [← MulOpposite.op_unop b, block_oppositeMatrixAction, ← hx]
  rw [← hy]
  exact hcomm x y

end Candidate2SpatialRight

#print axioms Candidate2SpatialRight.familyAntiunitary
#print axioms Candidate2SpatialRight.antiunitaryConj_star
#print axioms Candidate2SpatialRight.antiunitaryConj_isStarProjection
#print axioms Candidate2SpatialRight.oppositeAction
#print axioms Candidate2SpatialRight.block_oppositeMatrixAction
#print axioms Candidate2SpatialRight.commute_blocks_oppositeMatrixAction
#print axioms Candidate2SpatialRight.continuous_oppositeMatrixAction_wot
#print axioms Candidate2SpatialRight.oppositeAction_apply
