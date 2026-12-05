import SpectralEffectDensity
import ConcreteVectorState
import NormalizeNormalExpectation
import Mathlib.Analysis.Convex.Hull

/-! Domination of two bounded functionals on projections extends to
the positive cone of a concrete von Neumann algebra. -/
noncomputable section
open Set
open scoped ComplexOrder

namespace ExpectationGap.ProjectionDomination
open ConcreteVectorState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

theorem dominates_effects (M : VonNeumannAlgebra H)
    (f g : M.toStarSubalgebra →L[ℂ] ℂ) (C : ℝ)
    (hproj : ∀ p : M.toStarSubalgebra, IsStarProjection p → (f p).re ≤ C * (g p).re)
    (a : M.toStarSubalgebra) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (f a).re ≤ C * (g a).re := by
  let F : M.toStarSubalgebra →L[ℝ] ℝ := Complex.reCLM.comp (f.restrictScalars ℝ)
  let G : M.toStarSubalgebra →L[ℝ] ℝ := Complex.reCLM.comp (g.restrictScalars ℝ)
  let L := F - C • G
  have hc : Convex ℝ {x | L x ≤ 0} := convex_halfSpace_le L.toLinearMap.isLinear 0
  have hcl : IsClosed {x | L x ≤ 0} := isClosed_le L.continuous continuous_const
  have hsub : {p : M.toStarSubalgebra | IsStarProjection p} ⊆ {x | L x ≤ 0} := by
    intro p hp
    show (f p).re - C * (g p).re ≤ 0
    exact sub_nonpos.mpr (hproj p hp)
  have hh := Candidate2Spectral.effect_mem_closedConvexHull_projections M a ha ha1
  rw [closedConvexHull_eq_closure_convexHull] at hh
  have h := closure_minimal (convexHull_min hsub hc) hcl hh
  exact sub_nonpos.mp (show (f a).re - C * (g a).re ≤ 0 from h)

theorem dominates_positive (M : VonNeumannAlgebra H)
    (f g : M.toStarSubalgebra →L[ℂ] ℂ) (C : ℝ)
    (hproj : ∀ p : M.toStarSubalgebra, IsStarProjection p → (f p).re ≤ C * (g p).re)
    (a : M.toStarSubalgebra) (ha : 0 ≤ a) :
    (f a).re ≤ C * (g a).re := by
  by_cases h : a = 0
  · simp [h]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr h
  let s := ‖a‖⁻¹
  have hs : 0 < s := inv_pos.mpr hn
  have hae : 0 ≤ s • a := (smul_nonneg hs.le (show 0 ≤ a.val from ha) : 0 ≤ s • a.val)
  have ha1 : s • a ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hae).mp (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    simpa only [s, inv_mul_cancel₀ hn.ne'] using (le_rfl : (1 : ℝ) ≤ 1))
  have hle := dominates_effects M f g C hproj (s • a) hae ha1
  simp only [ContinuousLinearMap.map_smul_of_tower, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
  have hh : s * (f a).re ≤ s * (C * (g a).re) := by
    simpa only [mul_left_comm C s] using hle
  exact (mul_le_mul_iff_of_pos_left hs).mp hh

end ExpectationGap.ProjectionDomination
#print axioms ExpectationGap.ProjectionDomination.dominates_positive
