import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Algebra.Group.Center

/-!
# Integrating a bounded operator family in the strong topology

The orbit of each vector is strongly measurable; there is no norm
measurability assumption on the map into the operator algebra. The
double commutant test keeps the result in the original von Neumann
algebra. The kernel may be complex, as needed for the shifted Gaussian.
-/
open MeasureTheory Set Filter
namespace ExpectationGap.WeakOperatorSmearing
noncomputable section
variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace H] in
theorem integrable_kernel_orbit (k : X → ℂ) (hk : Integrable k μ)
    (A : X → H →L[ℂ] H) (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ)
    {C : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) (x : H) :
    Integrable (fun t => k t • A t x) μ :=
  (hk.norm.mul_const (C * ‖x‖)).mono' (hk.aestronglyMeasurable.smul (hA x))
    (Eventually.of_forall fun t => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((A t).le_of_opNorm_le (hC t) x) (norm_nonneg _))

/-- The integral is a bounded operator, constructed by applying to vectors first. -/
def smear (k : X → ℂ) (hk : Integrable k μ)
    (A : X → H →L[ℂ] H) (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ)
    {C : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) : H →L[ℂ] H :=
  (show H →ₗ[ℂ] H from
    { toFun := fun x => ∫ t, k t • A t x ∂μ
      map_add' := fun x y => by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_kernel_orbit k hk A hA hC x)
          (integrable_kernel_orbit k hk A hA hC y)
      map_smul' := fun c x => by
        simp_rw [map_smul, smul_comm (k _) c]
        exact integral_smul c _ }).mkContinuous ((∫ t, ‖k t‖ ∂μ) * C) (fun x => by
    change ‖∫ t, k t • A t x ∂μ‖ ≤ _
    calc
      _ ≤ ∫ t, ‖k t‖ * (C * ‖x‖) ∂μ :=
        norm_integral_le_of_norm_le (hk.norm.mul_const _) (by
          exact Filter.Eventually.of_forall fun t => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left ((A t).le_of_opNorm_le (hC t) x) (norm_nonneg _))
      _ = _ := by rw [integral_mul_const, mul_assoc])

omit [CompleteSpace H] in
theorem smear_apply (k : X → ℂ) (hk : Integrable k μ)
    (A : X → H →L[ℂ] H) (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ)
    {C : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) (x : H) :
    smear k hk A hA hC x = ∫ t, k t • A t x ∂μ := rfl

theorem smear_mem_bicommutant (M : Set (H →L[ℂ] H)) (k : X → ℂ) (hk : Integrable k μ)
    (A : X → H →L[ℂ] H) (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ)
    {C : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) (hM : ∀ t, A t ∈ M) :
    smear k hk A hA hC ∈ centralizer (centralizer M) := by
  intro S hS
  ext x
  change S (∫ t, k t • A t x ∂μ) = ∫ t, k t • A t (S x) ∂μ
  rw [← S.integral_comp_comm (integrable_kernel_orbit k hk A hA hC x)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change S (k t • A t x) = k t • A t (S x)
    rw [map_smul]
    exact congrArg (fun y : H => k t • y) (DFunLike.congr_fun ((hS (A t) (hM t)).symm) x)

end
end ExpectationGap.WeakOperatorSmearing
