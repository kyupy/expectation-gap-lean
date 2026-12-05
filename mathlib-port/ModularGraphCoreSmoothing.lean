import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two graph closures for a Gaussian analytic core

For a fixed smoothing parameter, the vector and its image are bounded
operators. A dense ordinary orbit can therefore be replaced by the
whole Hilbert space at that parameter. Graph convergence of the
smoothers then gives the analytic graph core. The scalar Gaussian
bounds are supplied separately for the eventual spectral calculus.
-/

open Filter Set
open scoped Topology

namespace ExpectationGap.ModularGraphCoreSmoothing

noncomputable section

section Graph

variable {E I T : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- At each fixed smoothing parameter boundedness of both entries
extends the graph relation from the original dense orbit. -/
theorem graphClosure_of_bounded_image
    (d : Set E) (hd : Dense d) (η ηShift : I → E) (B C : E →L[ℂ] E)
    (hOrbit : ∀ x ∈ d, (B x, C x) ∈ range (fun i => (η i, ηShift i))) :
    ∀ x, (B x, C x) ∈ closure (range (fun i => (η i, ηShift i))) := by
  let K := closure (range (fun i => (η i, ηShift i)))
  let f : E → E × E := fun x => (B x, C x)
  have hf : Continuous f := B.continuous.prodMk C.continuous
  have hsub : d ⊆ f ⁻¹' K := fun x hx => subset_closure (hOrbit x hx)
  exact fun x => closure_minimal hsub (isClosed_closure.preimage hf) (hd x)

/-- First take the dense ordinary orbit at fixed smoothing parameter;
then take the graph limit as smoothing is removed. -/
theorem graphCore_of_bounded_smoothing (S : E →ₗ.[ℂ] E)
    (d : Set E) (hd : Dense d) (η ηShift : I → E)
    (l : Filter T) [l.NeBot] (B C : T → E →L[ℂ] E)
    (hOrbit : ∀ t x, x ∈ d → (B t x, C t x) ∈ range (fun i => (η i, ηShift i)))
    (hApprox : ∀ p ∈ S.graph, Tendsto (fun t => (B t p.1, C t p.1)) l (𝓝 p)) :
    (S.graph : Set (E × E)) ⊆ closure (range (fun i => (η i, ηShift i))) := by
  intro p hp
  exact isClosed_closure.mem_of_tendsto (hApprox p hp) (Eventually.of_forall fun t =>
    graphClosure_of_bounded_image d hd η ηShift (B t) (C t) (hOrbit t) p.1)

/-- A strongly convergent family of smoothers automatically converges
in the graph topology when the bounded operator for the second entry
agrees on the domain with smoothing the original operator image. -/
theorem graphCore_of_commuting_smoothing (S : E →ₗ.[ℂ] E)
    (d : Set E) (hd : Dense d) (η ηShift : I → E)
    (l : Filter T) [l.NeBot] (B C : T → E →L[ℂ] E)
    (hOrbit : ∀ t x, x ∈ d → (B t x, C t x) ∈ range (fun i => (η i, ηShift i)))
    (hComm : ∀ t p, p ∈ S.graph → C t p.1 = B t p.2)
    (hStrong : ∀ x, Tendsto (fun t => B t x) l (𝓝 x)) :
    (S.graph : Set (E × E)) ⊆ closure (range (fun i => (η i, ηShift i))) :=
  graphCore_of_bounded_smoothing S d hd η ηShift l B C hOrbit (by
    intro p hp
    have hh : Tendsto (fun t => C t p.1) l (𝓝 p.2) :=
      (hStrong p.2).congr fun t => (hComm t p hp).symm
    simpa only [Prod.eta] using (hStrong p.1).prodMk_nhds hh)

end Graph

section Gaussian

/-- Gaussian smoothing as a function of the positive modular spectral
parameter, with the value zero off its positive spectral support. -/
def gaussianCutoff (t : ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator (fun r => Real.exp (-t * (Real.log r)^2))

theorem gaussianCutoff_measurable (t : ℝ) : Measurable (gaussianCutoff t) :=
  (Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.pow_const 2))).indicator
    measurableSet_Ioi

theorem gaussianCutoff_nonneg (t r : ℝ) : 0 ≤ gaussianCutoff t r := by
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [gaussianCutoff, indicator_of_mem hr]
    exact Real.exp_nonneg _
  · simp [gaussianCutoff, hr]

theorem gaussianCutoff_le_one {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    gaussianCutoff t r ≤ 1 := by
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [gaussianCutoff, indicator_of_mem hr, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)
  · simp [gaussianCutoff, hr]

/-- For a fixed positive width, the Gaussian times the spectral
coordinate remains bounded. Completing the square gives an exact cap. -/
theorem spectral_mul_gaussianCutoff_le {t : ℝ} (ht : 0 < t) (r : ℝ) :
    |r * gaussianCutoff t r| ≤ Real.exp ((4 * t)⁻¹) := by
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have hr' : 0 < r := hr
    rw [gaussianCutoff, indicator_of_mem hr,
      abs_of_nonneg (mul_nonneg hr'.le (Real.exp_nonneg _))]
    calc
      _ = Real.exp (Real.log r - t * (Real.log r)^2) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hr', neg_mul]
      _ ≤ _ := by
        rw [Real.exp_le_exp, inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 4 * t)]
        nlinarith [sq_nonneg (2 * t * Real.log r - 1)]
  · simp only [gaussianCutoff, indicator_of_notMem hr, mul_zero, abs_zero]
    exact Real.exp_nonneg _

/-- Dominating bound for convergence of the second graph coordinate. -/
theorem spectral_mul_gaussianCutoff_le_abs {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    |r * gaussianCutoff t r| ≤ |r| := by
  rw [abs_mul, abs_of_nonneg (gaussianCutoff_nonneg t r)]
  exact mul_le_of_le_one_right (abs_nonneg r) (gaussianCutoff_le_one ht r)

/-- Pointwise source convergence on the positive spectral support.
No statement at zero is needed for an injective modular operator. -/
theorem gaussianCutoff_tendsto_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => gaussianCutoff t r) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-t * (Real.log r)^2)) := by fun_prop
  simpa only [gaussianCutoff, indicator_of_mem (show r ∈ Ioi 0 from hr), neg_zero, zero_mul,
    Real.exp_zero] using hc.tendsto 0

end Gaussian
end
end ExpectationGap.ModularGraphCoreSmoothing
