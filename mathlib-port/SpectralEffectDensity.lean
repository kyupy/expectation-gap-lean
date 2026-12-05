import ConcreteEffectBound
import SymmetryProjectionFloor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-!
# Norm density of convex combinations of projections in the concrete range

The only spectral cut needed is the orthogonal complement of the kernel
of the positive part of `a + a - 1`. This uses continuous functional
calculus and the double-commutant definition, not a Borel functional
calculus or a WOT-closure theorem. Removing that cut and doubling the
remainder leaves another effect, giving dyadic norm approximants.
-/

noncomputable section

namespace Candidate2Spectral

open ContinuousLinearMap
open scoped CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Norm closure follows from the defining bicommutant equality. -/
theorem vonNeumann_isClosed (S : VonNeumannAlgebra H) :
    IsClosed (S.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← S.centralizer_centralizer]
  exact Set.isClosed_centralizer _

attribute [local instance] vonNeumann_isClosed

/-- Orthogonal projection onto the closed kernel of a bounded operator. -/
def kernelProjection (b : H →L[ℂ] H) : H →L[ℂ] H :=
  letI : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  b.ker.starProjection

theorem isStarProjection_kernelProjection (b : H →L[ℂ] H) :
    IsStarProjection (kernelProjection b) := by
  unfold kernelProjection
  exact isStarProjection_starProjection

theorem range_kernelProjection (b : H →L[ℂ] H) :
    (kernelProjection b).range = b.ker := by
  unfold kernelProjection
  exact b.ker.range_starProjection

open scoped InnerProductSpace in
theorem ker_kernelProjection (b : H →L[ℂ] H) :
    (kernelProjection b).ker = b.kerᗮ := by
  unfold kernelProjection
  exact b.ker.ker_starProjection

omit [CompleteSpace H] in
private theorem invariant_ker {b v : H →L[ℂ] H} (h : Commute b v) :
    b.ker ∈ Module.End.invtSubmodule v.toLinearMap := by
  refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun x hx => ?_
  change b (v x) = 0
  change b x = 0 at hx
  have hc := congrArg (fun f : H →L[ℂ] H => f x) h.eq
  change b (v x) = v (b x) at hc
  rw [hc, hx, map_zero]

/-- The kernel cut lies in the von Neumann algebra by commutant invariance. -/
theorem kernelProjection_mem (S : VonNeumannAlgebra H) {b : H →L[ℂ] H} (hb : b ∈ S) :
    kernelProjection b ∈ S := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (isStarProjection_kernelProjection b) S).2
  intro v hv
  rw [range_kernelProjection]
  exact invariant_ker ((VonNeumannAlgebra.mem_commutant_iff.mp hv) b hb)

/-- If the kernel is invariant under both the operator and its adjoint,
it reduces that operator, so the kernel projection commutes with it. -/
theorem kernelProjection_commutes {b v : H →L[ℂ] H}
    (h : Commute b v) (hstar : Commute b (star v)) :
    Commute (kernelProjection b) v := by
  apply (isStarProjection_kernelProjection b).isIdempotentElem.commute_iff.2
  rw [range_kernelProjection, ker_kernelProjection]
  refine ⟨invariant_ker h, orthogonal_mem_invtSubmodule ?_⟩
  simpa only [star_eq_adjoint] using invariant_ker hstar

private theorem mul_kernelProjection (b : H →L[ℂ] H) : b * kernelProjection b = 0 := by
  ext x
  change b (kernelProjection b x) = 0
  have h : kernelProjection b x ∈ (kernelProjection b).range := ⟨x, rfl⟩
  rw [range_kernelProjection] at h
  exact h

private theorem kernelProjection_mul_of_mul_eq_zero (b c : H →L[ℂ] H) (h : b * c = 0) :
    kernelProjection b * c = c := by
  let : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  ext x
  change b.ker.starProjection (c x) = c x
  apply b.ker.starProjection_eq_self_iff.2
  change b (c x) = 0
  exact congrArg (fun f : H →L[ℂ] H => f x) h

/-- For every effect choose a projection commuting with it such that
subtracting that projection from twice the effect gives a new effect. -/
theorem effect_split (S : VonNeumannAlgebra H) (a : S.toStarSubalgebra) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∃ p : S.toStarSubalgebra, IsStarProjection p ∧ Commute p a ∧
      0 ≤ a + a - p ∧ a + a - p ≤ 1 := by
  let x : H →L[ℂ] H := a
  have hx₀ : 0 ≤ x := ha₀
  have hx₁ : x ≤ 1 := ha₁
  have hxs : IsSelfAdjoint x := .of_nonneg hx₀
  let b : H →L[ℂ] H := x + x - 1
  have hb : b ∈ S.toStarSubalgebra := sub_mem (add_mem a.property a.property) (one_mem _)
  have hbs : IsSelfAdjoint b := (hxs.add hxs).sub (.one _)
  have hbpos : b⁺ ∈ S.toStarSubalgebra := by
    rw [CFC.posPart_def]
    exact cfcₙ_mem (𝕜' := ℂ) _ hb
  let q := kernelProjection (b⁺)
  let p := 1 - q
  have hqmem : q ∈ S := kernelProjection_mem S hbpos
  have hpmem : p ∈ S.toStarSubalgebra := sub_mem (one_mem _) hqmem
  have hq : IsStarProjection q := isStarProjection_kernelProjection _
  have hp : IsStarProjection p := hq.one_sub
  have hbx : Commute b x := ((Commute.refl x).add_left (Commute.refl x)).sub_left (Commute.one_left _)
  have hbpx : Commute b⁺ x := by
    rw [CFC.posPart_def]
    exact hbx.cfcₙ_real _
  have hqx : Commute q x := kernelProjection_commutes hbpx (by rwa [hxs.star_eq])
  have hpx : Commute p x := (Commute.one_left x).sub_left hqx
  have hbpos0 : 0 ≤ b⁺ := CFC.posPart_nonneg b
  have hbneg0 : 0 ≤ b⁻ := CFC.negPart_nonneg b
  have hbn : ‖b‖ ≤ 1 := Candidate2Effects.centered_effect_norm x hx₀ hx₁
  have hbpos1 : b⁺ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hbpos0).1
    ((CStarAlgebra.norm_posPart_le b).trans hbn)
  have hbneg1 : b⁻ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hbneg0).1
    ((CStarAlgebra.norm_negPart_le b).trans hbn)
  have hbq : b⁺ * q = 0 := mul_kernelProjection _
  have hqb : q * b⁺ = 0 := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hbpos0.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hbq
  have hpb : p * b⁺ = b⁺ := by
    dsimp only [p]
    rw [sub_mul, one_mul, hqb, sub_zero]
  have hbp : b⁺ * p = b⁺ := by
    dsimp only [p]
    rw [mul_sub, mul_one, hbq, sub_zero]
  have hqneg : q * b⁻ = b⁻ :=
    kernelProjection_mul_of_mul_eq_zero _ _ (CFC.posPart_mul_negPart b)
  have hnegq : b⁻ * q = b⁻ := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hbneg0.isSelfAdjoint.star_eq]
      using congrArg star hqneg
  have hplus : b⁺ ≤ p := by
    simpa only [hp.isSelfAdjoint.star_eq, hpb, hbp, mul_one, hp.isIdempotentElem.eq]
      using star_right_conjugate_le_conjugate hbpos1 p
  have hminus : b⁻ ≤ q := by
    simpa only [hq.isSelfAdjoint.star_eq, hqneg, hnegq, mul_one, hq.isIdempotentElem.eq]
      using star_right_conjugate_le_conjugate hbneg1 q
  have hparts : b⁺ - b⁻ = b := CFC.posPart_sub_negPart b hbs
  have hy₀ : 0 ≤ x + x - p := by
    convert add_nonneg hbpos0 (sub_nonneg.mpr hminus) using 1
    calc
      _ = b + q := by dsimp only [b, p]; abel
      _ = (b⁺ - b⁻) + q := congrArg (· + q) hparts.symm
      _ = _ := by abel
  have hy₁ : x + x - p ≤ 1 := by
    apply sub_nonneg.mp
    convert add_nonneg (sub_nonneg.mpr hplus) hbneg0 using 1
    calc
      _ = p - b := by dsimp only [b]; abel
      _ = p - (b⁺ - b⁻) := congrArg (p - ·) hparts.symm
      _ = _ := by abel
  refine ⟨⟨p, hpmem⟩, ⟨?_, ?_⟩, ?_, hy₀, hy₁⟩
  · exact Subtype.ext hp.isIdempotentElem.eq
  · exact Subtype.ext hp.isSelfAdjoint.star_eq
  · exact Subtype.ext hpx.eq

/-- Finite convex approximants with a quantitative dyadic bound. -/
theorem effect_convexHull_approx (S : VonNeumannAlgebra H) (n : ℕ) (a : S.toStarSubalgebra)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∃ c ∈ convexHull ℝ {e : S.toStarSubalgebra | IsStarProjection e},
      ‖a - c‖ ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing a with
  | zero =>
      refine ⟨0, subset_convexHull ℝ _ (IsStarProjection.zero _), ?_⟩
      rw [sub_zero, pow_zero]
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg a ha₀).2 ha₁
  | succ n ih =>
      obtain ⟨p, hp, -, hy₀, hy₁⟩ := effect_split S a ha₀ ha₁
      obtain ⟨d, hd, hdist⟩ := ih (a + a - p) hy₀ hy₁
      have hp' : p ∈ convexHull ℝ {e : S.toStarSubalgebra | IsStarProjection e} :=
        subset_convexHull ℝ _ hp
      have hv : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • d ∈
          convexHull ℝ {e : S.toStarSubalgebra | IsStarProjection e} :=
        (convex_iff_add_mem.1 (convex_convexHull ℝ _)) hp' hd (by norm_num) (by norm_num) (by norm_num)
      refine ⟨_, hv, ?_⟩
      have heq : a - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • d) =
          (1 / 2 : ℝ) • (a + a - p - d) := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), pow_succ']
      exact mul_le_mul_of_nonneg_left hdist (by norm_num)

/-- Every effect of a concrete von Neumann algebra lies in the norm-closed
convex hull of its projections. -/
theorem effect_mem_closedConvexHull_projections (S : VonNeumannAlgebra H) (a : S.toStarSubalgebra)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    a ∈ closedConvexHull ℝ {e : S.toStarSubalgebra | IsStarProjection e} := by
  rw [closedConvexHull_eq_closure_convexHull, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨c, hc, hdist⟩ := effect_convexHull_approx S n a ha₀ ha₁
  exact ⟨c, hc, (by simpa only [dist_eq_norm] using hdist : dist a c ≤ _).trans_lt hn⟩

open ExpectationGap.Statement Candidate2Hermitian in
/-- The symmetry-only tester gives the same effect floor on a concrete von Neumann range,
without assuming any bound on the full complex operator-norm defect. -/
theorem concrete_effect_floor_of_symDefect {A : Type*} [CStarAlgebra A]
    (S : VonNeumannAlgebra H) (j : S.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] S.toStarSubalgebra) (hT : boundedUnital T)
    (a : S.toStarSubalgebra) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    a - algebraMap ℝ S.toStarSubalgebra (symDefect j T / 2) ≤ hermitianPart T (j a) :=
  closedConvexHull_projection_floor_of_symDefect j hj T hT a
    (IsSelfAdjoint.of_nonneg ha₀) (effect_mem_closedConvexHull_projections S a ha₀ ha₁)

end Candidate2Spectral
