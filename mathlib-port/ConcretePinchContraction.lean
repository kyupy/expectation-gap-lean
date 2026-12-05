import ConvexOrbitDisplacement
import FiniteStepEffects
import HilbertPinching
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Finite pinching contracts a noncentral correspondence

For commuting left and opposite-right star representations, a unitary
conjugation action with no nonzero fixed vector gives a large left/right
difference. One of its real or imaginary parts still moves the vector by
more than five eighths of its norm; the finite spectral step loses at
most one eighth, by contractivity of both star representations. The
diagonal pinch then contracts squared norm by at least one sixteenth.

No normality of the representations is used here. This does not assert
existence of the required correspondence or the absence of its central
vectors in a particular inclusion.
-/

noncomputable section

open scoped BigOperators
open MulOpposite
open Candidate2Pinch Candidate2Steps

namespace Candidate2ConcretePinch

local notation "𝓑(" K ")" => (K →L[ℂ] K)

section Actions

variable {P K : Type*} [CStarAlgebra P]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The difference of left and opposite-right actions, linear in the algebra element. -/
def actionDifference (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) :
    P →ₗ[ℂ] 𝓑(K) :=
  L.toAlgHom.toLinearMap - R.toAlgHom.toLinearMap.comp (MulOpposite.opLinearEquiv ℂ).toLinearMap

theorem actionDifference_apply (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (a : P) :
    actionDifference L R a = L a - R (op a) := rfl

/-- Contractivity of star homomorphisms gives a bound of two for their difference. -/
theorem norm_actionDifference_le (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (a : P) :
    ‖actionDifference L R a‖ ≤ 2 * ‖a‖ := by
  rw [actionDifference_apply]
  calc
    _ ≤ ‖L a‖ + ‖R (op a)‖ := norm_sub_le _ _
    _ ≤ ‖a‖ + ‖a‖ := add_le_add (NonUnitalStarAlgHom.norm_apply_le L a)
      (NonUnitalStarAlgHom.norm_apply_le R (op a))
    _ = _ := (two_mul _).symm

def leftUnitary (L : P →⋆ₐ[ℂ] 𝓑(K)) (u : unitary P) : unitary 𝓑(K) :=
  ⟨L (u : P), Unitary.map_mem L u.property⟩

def rightUnitary (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (u : unitary P) : unitary 𝓑(K) :=
  ⟨R (op (u : P)), Unitary.map_mem R (MulOpposite.mem_unitary_iff.2 u.property)⟩

/-- The canonical unitary action on the correspondence. The inverse
on the right compensates exactly for the opposite multiplication. -/
def unitaryAction (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) : unitary P →* unitary 𝓑(K) where
  toFun u := leftUnitary L u * star (rightUnitary R u)
  map_one' := by
    apply Subtype.ext
    change L 1 * star (R (op 1)) = (1 : 𝓑(K))
    simp
  map_mul' u v := by
    apply Subtype.ext
    change L ((u : P) * (v : P)) * star (R (op ((u : P) * (v : P)))) =
      (L (u : P) * star (R (op (u : P)))) * (L (v : P) * star (R (op (v : P))))
    have h : Commute (L (v : P)) (star (R (op (u : P)))) := by
      rw [← map_star]
      exact hcomm _ _
    rw [MulOpposite.op_mul, map_mul, map_mul, star_mul]
    calc
      _ = L (u : P) * (L (v : P) * star (R (op (u : P)))) * star (R (op (v : P))) := by
        simp only [mul_assoc]
      _ = _ := by rw [h.eq]; simp only [mul_assoc]

theorem coe_unitaryAction (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (u : unitary P) :
    (unitaryAction L R hcomm u : 𝓑(K)) = (leftUnitary L u : 𝓑(K)) * star (rightUnitary R u : 𝓑(K)) :=
  rfl

theorem norm_unitaryAction_sub_eq (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (u : unitary P) (x : K) :
    ‖(unitaryAction L R hcomm u : 𝓑(K)) x - x‖ = ‖actionDifference L R (u : P) x‖ := by
  rw [coe_unitaryAction, Candidate2Orbit.norm_unitary_quotient_displacement (hcomm _ _)]
  rfl

theorem actionDifference_eq_zero_of_fixed (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (u : unitary P) (x : K)
    (h : (unitaryAction L R hcomm u : 𝓑(K)) x = x) : L u x = R (op (u : P)) x := by
  have he := norm_unitaryAction_sub_eq L R hcomm u x
  rw [h, sub_self, norm_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp he.symm)

open scoped ComplexStarModule in
omit [CompleteSpace K] in
/-- Taking a real or imaginary part loses at most a factor of two. -/
theorem exists_selfAdjoint_large_displacement (D : P →ₗ[ℂ] 𝓑(K)) (u : P) (hu : ‖u‖ ≤ 1) (x : K)
    (hmove : (5 / 4 : ℝ) * ‖x‖ < ‖D u x‖) :
    ∃ a : P, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ (5 / 8 : ℝ) * ‖x‖ < ‖D a x‖ := by
  let a : P := ℜ u
  let b : P := ℑ u
  have hsplit : D u x = D a x + Complex.I • D b x := by
    have he : D u = D a + Complex.I • D b := calc
      D u = D (a + Complex.I • b) := congrArg D (realPart_add_I_smul_imaginaryPart u).symm
      _ = _ := by rw [map_add, map_smul]
    exact congrArg (fun f : 𝓑(K) => f x) he
  have he : ‖D u x‖ ≤ ‖D a x‖ + ‖D b x‖ := by
    rw [hsplit]
    simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le (D a x) (Complex.I • D b x)
  by_cases ha : (5 / 8 : ℝ) * ‖x‖ < ‖D a x‖
  · exact ⟨a, (ℜ u).2, (realPart.norm_le u).trans hu, ha⟩
  · have hb : (5 / 8 : ℝ) * ‖x‖ < ‖D b x‖ := by linarith only [he, hmove, le_of_not_gt ha]
    exact ⟨b, (ℑ u).2, (imaginaryPart.norm_le u).trans hu, hb⟩

theorem displacement_of_norm_approx (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (a b : P) (x : K) (hclose : ‖a - b‖ ≤ 1 / 16)
    (hmove : (5 / 8 : ℝ) * ‖x‖ < ‖actionDifference L R a x‖) :
    ‖x‖ / 2 < ‖actionDifference L R b x‖ := by
  let D := actionDifference L R
  have he : D a x = D b x + D (a - b) x := by
    rw [map_sub, sub_apply]
    abel
  have hn : ‖D a x‖ ≤ ‖D b x‖ + ‖D (a - b) x‖ := by
    nth_rw 1 [he]
    exact norm_add_le _ _
  have hδ : ‖D (a - b) x‖ ≤ (1 / 8 : ℝ) * ‖x‖ := by
    refine (ContinuousLinearMap.le_opNorm (D (a - b)) x).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_actionDifference_le L R _).trans (by linarith only [hclose])
  change (5 / 8 : ℝ) * ‖x‖ < ‖D a x‖ at hmove
  change ‖x‖ / 2 < ‖D b x‖
  linarith only [hn, hδ, hmove]

private theorem isStarProjection_op {p : P} (hp : IsStarProjection p) : IsStarProjection (op p) := by
  refine ⟨?_, ?_⟩
  · exact congrArg op hp.isIdempotentElem.eq
  · exact congrArg op hp.isSelfAdjoint.star_eq

variable {ι : Type} [Fintype ι]

theorem left_projection_family (L : P →⋆ₐ[ℂ] 𝓑(K)) (d : StepData P ι) :
    OrthogonalProjectionsOn Finset.univ (fun i => L (d.proj i)) := by
  refine ⟨fun i _ => (d.projection i).map L, ?_⟩
  intro i _ j _ hij
  rw [← map_mul, d.orthogonal hij, map_zero]

theorem right_projection_family (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (d : StepData P ι) :
    OrthogonalProjectionsOn Finset.univ (fun i => R (op (d.proj i))) := by
  refine ⟨fun i _ => (isStarProjection_op (d.projection i)).map R, ?_⟩
  intro i _ j _ hij
  rw [← map_mul, ← MulOpposite.op_mul, d.orthogonal hij.symm, op_zero, map_zero]

theorem actionDifference_centeredValue (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (d : StepData P ι) :
    actionDifference L R d.centeredValue =
      step Finset.univ (fun i => L (d.proj i)) (fun i => (d.centeredCoeff i : ℂ)) -
      step Finset.univ (fun i => R (op (d.proj i))) (fun i => (d.centeredCoeff i : ℂ)) := by
  simp only [StepData.centeredValue, ← Complex.coe_smul, map_sum, map_smul,
    actionDifference_apply, step, smul_sub, Finset.sum_sub_distrib]

theorem centeredStep_pinch_contraction (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (d : StepData P ι) (x : K)
    (hmove : ‖x‖ / 2 ≤ ‖actionDifference L R d.centeredValue x‖) :
    ‖pinch Finset.univ (fun i => L (d.proj i)) (fun i => R (op (d.proj i))) x‖ ^ 2 ≤
      (15 / 16 : ℝ) * ‖x‖ ^ 2 := by
  rw [actionDifference_centeredValue] at hmove
  exact norm_sq_pinch_le_fifteen_sixteenths (left_projection_family L d) (right_projection_family R d)
    (fun _ _ _ _ => hcomm _ _) (fun i => (d.centeredCoeff i : ℂ))
    (fun i _ => d.complex_norm_centeredCoeff_le_one i) x hmove

private theorem norm_unitary_le_one (u : unitary P) : ‖(u : P)‖ ≤ 1 := by
  by_cases h : Nontrivial P
  · let _ := h
    exact (CStarRing.norm_coe_unitary u).le
  · let _ : Subsingleton P := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim (u : P) 0, norm_zero]
    exact zero_le_one

theorem exists_large_selfAdjoint_displacement (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b))
    (hfixed : ∀ y : K, (∀ u : unitary P, L u y = R (op (u : P)) y) → y = 0)
    {x : K} (hx : x ≠ 0) :
    ∃ a : P, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ (5 / 8 : ℝ) * ‖x‖ < ‖actionDifference L R a x‖ := by
  have hf (y : K) (hy : ∀ g : unitary P, (unitaryAction L R hcomm g : 𝓑(K)) y = y) : y = 0 :=
    hfixed y fun u => actionDifference_eq_zero_of_fixed L R hcomm u y (hy u)
  obtain ⟨u, hu⟩ := Candidate2Orbit.exists_unitary_displacement_gt_five_quarters
    (unitaryAction L R hcomm) hf hx
  rw [norm_unitaryAction_sub_eq] at hu
  exact exists_selfAdjoint_large_displacement (actionDifference L R) (u : P) (norm_unitary_le_one u) x hu

end Actions

section Concrete

attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A nonzero vector in a correspondence with no nonzero central vector
admits a finite orthogonal spectral pinch with the specified contraction. -/
theorem exists_concrete_pinch_contraction (S : VonNeumannAlgebra H)
    (L : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (R : S.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b))
    (hfixed : ∀ y : K, (∀ u : unitary S.toStarSubalgebra,
      L u y = R (op (u : S.toStarSubalgebra)) y) → y = 0)
    {x : K} (hx : x ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (d : StepData S.toStarSubalgebra I),
      ‖x‖ / 2 < ‖actionDifference L R d.centeredValue x‖ ∧
      ‖pinch Finset.univ (fun i => L (d.proj i)) (fun i => R (op (d.proj i))) x‖ ^ 2 ≤
        (15 / 16 : ℝ) * ‖x‖ ^ 2 := by
  obtain ⟨a, ha, hnorm, hmove⟩ := exists_large_selfAdjoint_displacement L R hcomm hfixed hx
  obtain ⟨I, hI, d, -, hclose⟩ := selfAdjoint_contraction_step_approx_one_sixteenth S a ha hnorm
  let : Fintype I := hI
  have hd := displacement_of_norm_approx L R a d.centeredValue x hclose hmove
  exact ⟨I, hI, d, hd, centeredStep_pinch_contraction L R hcomm d x hd.le⟩

end Concrete

end Candidate2ConcretePinch
