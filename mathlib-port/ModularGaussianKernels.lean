import ModularGraphCoreSmoothing
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two integrable time kernels for the modular spectral graph. -/
open MeasureTheory Complex
namespace ExpectationGap.ModularGaussianKernels
open ModularGraphCoreSmoothing
noncomputable section

def mass (a : ℝ) : ℂ := ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ)
def timeKernel (a q : ℝ) (s : ℝ) : ℂ :=
  (mass a)⁻¹ * exp (-(a : ℂ) * s^2 + (-(2 : ℂ) * a * q * I) * s + a * (q : ℂ)^2)
def character (s ℓ : ℝ) : ℂ := exp (I * ℓ * s)

theorem timeKernel_integrable {a : ℝ} (ha : 0 < a) (q : ℝ) : Integrable (timeKernel a q) :=
  (integrable_cexp_quadratic (b := (a : ℂ)) (by simpa using ha)
    (-(2 : ℂ) * a * q * I) (a * (q : ℂ)^2)).const_mul _

theorem timeKernel_fourier {a : ℝ} (ha : 0 < a) (q ℓ : ℝ) :
    ∫ s : ℝ, timeKernel a q s * character s ℓ =
      exp (((q * ℓ - (4 * a)⁻¹ * ℓ^2 : ℝ) : ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmass : mass a ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) haC))
  let c : ℂ := -(2 : ℂ) * a * q * I + I * ℓ
  let d : ℂ := a * (q : ℂ)^2
  have he (s : ℝ) : timeKernel a q s * character s ℓ =
      (mass a)⁻¹ * exp (-(a : ℂ) * s^2 + c * s + d) := by
    unfold timeKernel character
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [c, d]; ring
  simp_rw [he, integral_const_mul]
  rw [integral_cexp_quadratic (b := -(a : ℂ)) (by simpa using ha) c d, neg_neg]
  change (mass a)⁻¹ * (mass a * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hmass, one_mul]
  congr 1
  push_cast
  dsimp [c, d]; field_simp
  linear_combination (a : ℂ)^2 * (q : ℂ)^2 * (4 : ℂ) * Complex.I_sq +
    (-4 : ℂ) * a * q * ℓ * Complex.I_sq + (ℓ : ℂ)^2 * Complex.I_sq

theorem source_kernel_formula {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ s : ℝ, timeKernel a 0 s * character s (Real.log r) =
      (gaussianCutoff ((4 * a)⁻¹) r : ℂ) := by
  rw [timeKernel_fourier ha, ← Complex.ofReal_exp]
  simp [gaussianCutoff, hr, neg_mul]

theorem image_kernel_formula {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ s : ℝ, timeKernel a 1 s * character s (Real.log r) =
      (r : ℂ) * (gaussianCutoff ((4 * a)⁻¹) r : ℂ) := by
  rw [timeKernel_fourier ha, ← Complex.ofReal_exp]
  simp [gaussianCutoff, hr, sub_eq_add_neg, Real.exp_add, Real.exp_log, neg_mul]

end
end ExpectationGap.ModularGaussianKernels
