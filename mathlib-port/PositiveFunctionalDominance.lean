import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Real.Sqrt

/-!
# Fixed-state vector transfer

These estimates use the Loewner order on bounded operators on a complex
Hilbert space. Mathlib's inner product is conjugate-linear in its first
argument; the real quadratic coefficients are independent of this choice.
-/

open scoped InnerProductSpace

namespace Candidate2Dominance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bound on perturbing the vector in a quadratic coefficient. -/
theorem coefficient_sub_le_opNorm (K : H →L[ℂ] H) (η Ω : H) :
    ‖⟪K η, η⟫_ℂ - ⟪K Ω, Ω⟫_ℂ‖ ≤ ‖K‖ * ((‖η‖ + ‖Ω‖) * ‖η - Ω‖) := by
  rw [show ⟪K η, η⟫_ℂ - ⟪K Ω, Ω⟫_ℂ =
    ⟪K (η - Ω), η⟫_ℂ + ⟪K Ω, η - Ω⟫_ℂ by
      simp only [map_sub, inner_sub_left, inner_sub_right, sub_add_sub_cancel]]
  calc
    _ ≤ ‖⟪K (η - Ω), η⟫_ℂ‖ + ‖⟪K Ω, η - Ω⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖K (η - Ω)‖ * ‖η‖ + ‖K Ω‖ * ‖η - Ω‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (‖K‖ * ‖η - Ω‖) * ‖η‖ + (‖K‖ * ‖Ω‖) * ‖η - Ω‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _))
    _ = _ := by rw [add_mul, mul_add]; ac_rfl

private theorem re_coefficient_le_of_le {T U : H →L[ℂ] H} (h : T ≤ U) (Ω : H) :
    (⟪T Ω, Ω⟫_ℂ).re ≤ (⟪U Ω, Ω⟫_ℂ).re := by
  have him := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left Ω
  change 0 ≤ (⟪(U - T) Ω, Ω⟫_ℂ).re at him
  simpa only [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg] using him

variable [CompleteSpace H]

/-- An effect coefficient is Lipschitz on norm-bounded sets of vectors. -/
theorem effect_coefficient_sub_le (K : H →L[ℂ] H) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (η Ω : H) :
    ‖⟪K η, η⟫_ℂ - ⟪K Ω, Ω⟫_ℂ‖ ≤ (‖η‖ + ‖Ω‖) * ‖η - Ω‖ :=
  (coefficient_sub_le_opNorm K η Ω).trans
    (mul_le_of_le_one_left (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) ((CStarAlgebra.norm_le_one_iff_of_nonneg K hK0).2 hK1))

/-- The square-norm of applying an effect is bounded by its quadratic coefficient. -/
theorem norm_sq_apply_le_effect (S : H →L[ℂ] H) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (Ω : H) :
    ‖S Ω‖ ^ 2 ≤ (⟪S Ω, Ω⟫_ℂ).re := by
  have hs : star S = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hsq : S * S ≤ S := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one
    hS0 ((CStarAlgebra.norm_le_one_iff_of_nonneg S hS0).2 hS1)
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,
    ← ContinuousLinearMap.star_eq_adjoint, hs]
  exact re_coefficient_le_of_le hsq Ω

/-- The loss of mass controls the squared distance between `Ω` and `S Ω`. -/
theorem complement_norm_sq_le (S : H →L[ℂ] H) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (Ω : H) :
    ‖(1 - S) Ω‖ ^ 2 ≤ (⟪(1 - S) Ω, Ω⟫_ℂ).re :=
  norm_sq_apply_le_effect (1 - S) (sub_nonneg.mpr hS1) (sub_le_self 1 hS0) Ω

/-- A uniform, square-root error for changing the vector in an effect
coefficient, with a given bound on the loss of mass. -/
theorem fixed_state_coefficient_error (K S : H →L[ℂ] H) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (Ω : H) {κ : ℝ}
    (hκ : (⟪(1 - S) Ω, Ω⟫_ℂ).re ≤ κ) :
    ‖⟪K (S Ω), S Ω⟫_ℂ - ⟪K Ω, Ω⟫_ℂ‖ ≤ 2 * ‖Ω‖ * Real.sqrt κ := by
  have hη : ‖S Ω‖ ≤ ‖Ω‖ := (S.le_opNorm Ω).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((CStarAlgebra.norm_le_one_iff_of_nonneg S hS0).2 hS1))
  have hdist : ‖S Ω - Ω‖ ≤ Real.sqrt κ := by
    rw [norm_sub_rev]
    change ‖(1 - S) Ω‖ ≤ Real.sqrt κ
    exact Real.le_sqrt_of_sq_le ((complement_norm_sq_le S hS0 hS1 Ω).trans hκ)
  calc
    _ ≤ (‖S Ω‖ + ‖Ω‖) * ‖S Ω - Ω‖ := effect_coefficient_sub_le K hK0 hK1 (S Ω) Ω
    _ ≤ (‖Ω‖ + ‖Ω‖) * Real.sqrt κ :=
      mul_le_mul (add_le_add_left hη _) hdist (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [two_mul]

/-- The same transfer written in terms of the original mass and the mass
retained by the contraction. -/
theorem fixed_state_mass_error (K S : H →L[ℂ] H) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (Ω : H) {M κ : ℝ}
    (hM : ‖Ω‖ ^ 2 ≤ M) (hκ : ‖Ω‖ ^ 2 - (⟪S Ω, Ω⟫_ℂ).re ≤ κ) :
    ‖⟪K (S Ω), S Ω⟫_ℂ - ⟪K Ω, Ω⟫_ℂ‖ ≤ 2 * Real.sqrt (M * κ) := by
  have hnorm : (⟪Ω, Ω⟫_ℂ).re = ‖Ω‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Ω
  have hcomp : (⟪(1 - S) Ω, Ω⟫_ℂ).re ≤ κ := by
    change (⟪Ω - S Ω, Ω⟫_ℂ).re ≤ κ
    rwa [inner_sub_left, Complex.sub_re, hnorm]
  calc
    _ ≤ 2 * ‖Ω‖ * Real.sqrt κ := fixed_state_coefficient_error K S hK0 hK1 hS0 hS1 Ω hcomp
    _ ≤ 2 * Real.sqrt M * Real.sqrt κ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hM) zero_le_two) (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.sqrt_mul ((sq_nonneg ‖Ω‖).trans hM)]

end Candidate2Dominance
