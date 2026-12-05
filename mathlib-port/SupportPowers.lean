import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The projection onto the fixed space of an effect

For a positive contraction `a` on a complex Hilbert space the projection
onto the fixed space lies in every concrete von Neumann algebra containing
`a`. Its complement projects onto the closed range of `1 - a`.
The powers of `a` converge to the fixed-space projection in the strong
operator topology.
-/

open Filter
open scoped InnerProductSpace Topology

namespace Candidate2Support

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed subspace of fixed vectors of a bounded operator. -/
abbrev fixedSubspace (a : H →L[ℂ] H) : Submodule ℂ H :=
  (1 - a).ker

@[simp]
theorem mem_fixedSubspace_iff (a : H →L[ℂ] H) (x : H) :
    x ∈ fixedSubspace a ↔ a x = x := by
  change x - a x = 0 ↔ a x = x
  exact sub_eq_zero.trans eq_comm

variable [CompleteSpace H]

/-- Orthogonal projection onto the `1`-eigenspace, even if that space is zero. -/
noncomputable def fixedProjection (a : H →L[ℂ] H) : H →L[ℂ] H :=
  (fixedSubspace a).starProjection

@[simp]
theorem range_fixedProjection (a : H →L[ℂ] H) :
    (fixedProjection a).range = fixedSubspace a :=
  Submodule.range_starProjection _

theorem isStarProjection_fixedProjection (a : H →L[ℂ] H) :
    IsStarProjection (fixedProjection a) :=
  isStarProjection_starProjection

theorem mul_fixedProjection (a : H →L[ℂ] H) :
    a * fixedProjection a = fixedProjection a := by
  ext x
  exact (mem_fixedSubspace_iff a _).mp (Submodule.starProjection_apply_mem (fixedSubspace a) x)

theorem fixedProjection_mul (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) :
    fixedProjection a * a = fixedProjection a := by
  simpa only [star_mul, ha.star_eq, (isStarProjection_fixedProjection a).isSelfAdjoint.star_eq]
    using congrArg star (mul_fixedProjection a)

/-- The commutant preserves the fixed space, so its orthogonal projection
belongs to the bicommutant. No positivity is required for this membership. -/
theorem fixedProjection_mem (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M) :
    fixedProjection a ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (isStarProjection_fixedProjection a) M).mpr
  intro b hb
  rw [range_fixedProjection]
  change fixedSubspace a ≤ (fixedSubspace a).comap b.toLinearMap
  intro x hx
  have hcomm : a * b = b * a := (VonNeumannAlgebra.mem_commutant_iff.mp hb) a ha
  apply (mem_fixedSubspace_iff a (b x)).mpr
  rw [show a (b x) = b (a x) from DFunLike.congr_fun hcomm x,
    (mem_fixedSubspace_iff a x).mp hx]

/-- For a self-adjoint operator, the complement of the fixed-space projection
is the orthogonal projection onto the closure of the range of `1 - a`. -/
theorem complement_range_fixedProjection (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) :
    (1 - fixedProjection a).range = (1 - a).range.topologicalClosure := by
  have hs : star (1 - a) = 1 - a := by simp only [star_sub, star_one, ha.star_eq]
  calc
    _ = (fixedSubspace a)ᗮ := by
      rw [fixedProjection, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection]
    _ = _ := by
      change (1 - a).kerᗮ = _
      rw [ContinuousLinearMap.orthogonal_ker, ← ContinuousLinearMap.star_eq_adjoint, hs]

/-- The fixed projection of an effect lies in the given algebra and cuts
the effect down to the identity on that subspace. -/
theorem effect_fixedProjection (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha0 : 0 ≤ a) :
    fixedProjection a ∈ M ∧ IsStarProjection (fixedProjection a) ∧
      a * fixedProjection a = fixedProjection a ∧ fixedProjection a * a = fixedProjection a :=
  ⟨fixedProjection_mem M ha, isStarProjection_fixedProjection a, mul_fixedProjection a,
    fixedProjection_mul a (IsSelfAdjoint.of_nonneg ha0)⟩

omit [CompleteSpace H] in
private theorem re_coefficient_mono (x : H) :
    Monotone (fun T : H →L[ℂ] H ↦ (⟪T x, x⟫_ℂ).re) := by
  intro T U h
  have hpos := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  change 0 ≤ (⟪(U - T) x, x⟫_ℂ).re at hpos
  simpa only [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg] using hpos

private theorem pow_apply_cauchy (a : H →L[ℂ] H) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : H) :
    CauchySeq (fun n : ℕ ↦ (a ^ n) x) := by
  let q (n : ℕ) : ℝ := (⟪(a ^ n) x, x⟫_ℂ).re
  have hanti : Antitone (a ^ · : ℕ → H →L[ℂ] H) := CStarAlgebra.pow_antitone ha1 ha0
  have hqanti : Antitone q := (re_coefficient_mono x).comp_antitone hanti
  have hq0 (n : ℕ) : 0 ≤ q n :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CStarAlgebra.pow_nonneg a n ha0)).re_inner_nonneg_left x
  have hq : CauchySeq q := (tendsto_atTop_ciInf hqanti ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact hq0 n⟩).cauchySeq
  refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hq (ε ^ 2) (pow_pos hε 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  let d := a ^ N - a ^ n
  have hd0 : 0 ≤ d := sub_nonneg.mpr (hanti hn)
  have hd1 : d ≤ 1 := (sub_le_self _ (CStarAlgebra.pow_nonneg a n ha0)).trans (by
    simpa only [pow_zero] using hanti (Nat.zero_le N))
  have hstar : star d = d := (IsSelfAdjoint.of_nonneg hd0).star_eq
  have hsq : d * d ≤ d := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one
    hd0 ((CStarAlgebra.norm_le_one_iff_of_nonneg d hd0).2 hd1)
  have hs : ‖d x‖ ^ 2 ≤ q N - q n := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,
      ← ContinuousLinearMap.star_eq_adjoint, hstar]
    calc
      _ ≤ (⟪d x, x⟫_ℂ).re := re_coefficient_mono x hsq
      _ = _ := by simp only [d, q, sub_apply, inner_sub_left, Complex.sub_re]
  have hm := hN n hn
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hqanti hn))] at hm
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hs.trans_lt hm)

/-- Strong convergence of the powers of an effect, expressed pointwise
in the Hilbert-space norm. -/
theorem powers_apply_tendsto (a : H →L[ℂ] H) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : H) :
    Tendsto (fun n : ℕ ↦ (a ^ n) x) atTop (𝓝 (fixedProjection a x)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (pow_apply_cauchy a ha0 ha1 x)
  have hfixed : a y = y := by
    have hshift : Tendsto (fun n : ℕ ↦ (a ^ (n + 1)) x) atTop (𝓝 y) :=
      hy.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun n : ℕ ↦ a ((a ^ n) x)) atTop (𝓝 (a y)) :=
      (a.continuous.tendsto y).comp hy
    exact tendsto_nhds_unique hmul (by simpa only [pow_succ', mul_apply_eq_comp] using hshift)
  have hsa : star a = a := (IsSelfAdjoint.of_nonneg ha0).star_eq
  have hyproj : fixedProjection a x = y := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((mem_fixedSubspace_iff a y).mpr hfixed)
    intro w hw
    have hwfix : a w = w := (mem_fixedSubspace_iff a w).mp hw
    have hp (n : ℕ) : (a ^ n) w = w := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hwfix]
    have hcoeff (n : ℕ) : ⟪(a ^ n) x, w⟫_ℂ = ⟪x, w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_pow, hsa, hp n]
    have hlim : Tendsto (fun n : ℕ ↦ ⟪(a ^ n) x, w⟫_ℂ) atTop (𝓝 ⟪y, w⟫_ℂ) :=
      hy.inner tendsto_const_nhds
    rw [inner_sub_left, sub_eq_zero]
    exact tendsto_nhds_unique (f := fun _ : ℕ ↦ ⟪x, w⟫_ℂ) tendsto_const_nhds
      (by simpa only [hcoeff] using hlim)
  simpa only [hyproj] using hy

/-- Convergence in Mathlib's topology of pointwise convergence on bounded
operators, also called the strong operator topology. -/
theorem powers_tendsto_sot (a : H →L[ℂ] H) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (fun n : ℕ ↦ (show H →Lₚₜ[ℂ] H from a ^ n)) atTop
      (𝓝 (show H →Lₚₜ[ℂ] H from fixedProjection a)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr (powers_apply_tendsto a ha0 ha1)

end Candidate2Support
