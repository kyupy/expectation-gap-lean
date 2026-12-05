import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform approximation of central-carrier coefficients

If vectors are approximated strongly by finite-row cutoffs, the resulting
matrix coefficients converge *uniformly in every operator of a norm-bounded
family*. Consequently continuity of the finite coefficients suffices to
obtain continuity of the full coefficients. The cutoff filter need not have
a countable basis.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Candidate2CarrierCoefficient

variable {D I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bilinear tail estimate with a bound independent of the operator. -/
theorem coefficient_tail_bound (T : H →L[ℂ] H) {C : ℝ} (hT : ‖T‖ ≤ C)
    (x y x' y' : H) :
    ‖⟪y, T x⟫_ℂ - ⟪y', T x'⟫_ℂ‖ ≤
      ‖y - y'‖ * (C * ‖x‖) + ‖y'‖ * (C * ‖x - x'‖) := by
  calc
    _ = ‖⟪y - y', T x⟫_ℂ + ⟪y', T (x - x')⟫_ℂ‖ := by
      rw [inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
    _ ≤ ‖⟪y - y', T x⟫_ℂ‖ + ‖⟪y', T (x - x')⟫_ℂ‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT x) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT (x - x')) (norm_nonneg _)))

/-- For a norm-bounded operator family the finite-cut coefficients converge
uniformly on its parameter space, not just separately for each operator. -/
theorem tendstoUniformly_coefficient (l : Filter I)
    (T : D → H →L[ℂ] H) (C : ℝ) (hT : ∀ d, ‖T d‖ ≤ C)
    {x y : H} {u v : I → H}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    TendstoUniformly (fun i d => ⟪v i, T d (u i)⟫_ℂ)
      (fun d => ⟪y, T d x⟫_ℂ) l := by
  have hx : Tendsto (fun i => ‖x - u i‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((show Tendsto (fun _ : I => x) l (𝓝 x) from tendsto_const_nhds).sub hu).norm
  have hy : Tendsto (fun i => ‖y - v i‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((show Tendsto (fun _ : I => y) l (𝓝 y) from tendsto_const_nhds).sub hv).norm
  have hlim : Tendsto (fun i => ‖y - v i‖ * (C * ‖x‖) + ‖v i‖ * (C * ‖x - u i‖))
      l (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_add] using
      (hy.mul_const (C * ‖x‖)).add (hv.norm.mul (hx.const_mul C))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with i hi d
  rw [dist_eq_norm]
  exact (coefficient_tail_bound (T d) (hT d) x y (u i) (v i)).trans_lt hi

/-- Continuity from finite coefficients on a strongly resolving row.  The
formulation with a carrier map also works for a proper central summand. -/
theorem continuous_coefficient_of_carrier_cuts [TopologicalSpace D]
    (l : Filter I) [l.NeBot]
    (T : D → H →L[ℂ] H) (C : ℝ) (hT : ∀ d, ‖T d‖ ≤ C)
    (q : I → H → H) (z : H → H)
    (hq : ∀ x, Tendsto (fun i => q i x) l (𝓝 (z x)))
    (hz : ∀ d x y, ⟪z y, T d (z x)⟫_ℂ = ⟪y, T d x⟫_ℂ)
    (hc : ∀ i x y, Continuous (fun d => ⟪q i y, T d (q i x)⟫_ℂ))
    (x y : H) : Continuous (fun d => ⟪y, T d x⟫_ℂ) := by
  have ht := tendstoUniformly_coefficient l T C hT (hq x) (hq y)
  have hcont := ht.continuous (Frequently.of_forall fun i => hc i x y)
  simpa only [hz] using hcont

end Candidate2CarrierCoefficient

#print axioms Candidate2CarrierCoefficient.coefficient_tail_bound
#print axioms Candidate2CarrierCoefficient.tendstoUniformly_coefficient
#print axioms Candidate2CarrierCoefficient.continuous_coefficient_of_carrier_cuts
