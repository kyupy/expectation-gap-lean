import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import ColumnAveragingSemigroup

/-! Pointwise WOT continuity of the finite right-column action. The action
is first defined on all functions into the operator space. No norm bound,
normality, or normalization is needed for this topological step. -/

open scoped BigOperators InnerProductSpace

namespace ExpectationGap.ColumnAveraging

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype ι]

/-- The right-column formula in pointwise WOT coordinates. For a
column a in P ⊂ A, use shift i x = x aᵢ*. -/
noncomputable def rightAction (shift : ι → X → X) (a : ι → H →L[ℂ] H)
    (φ : X → H →WOT[ℂ] H) (x : X) : H →WOT[ℂ] H :=
  .ofCLM (∑ i, (φ (shift i x)).toCLM.comp (a i))

/-- Each coefficient of the right-column formula is a finite sum of
coefficients with fixed input vectors aᵢu. -/
theorem rightAction_inner (shift : ι → X → X) (a : ι → H →L[ℂ] H)
    (φ : X → H →WOT[ℂ] H) (x : X) (u v : H) :
    ⟪v, rightAction shift a φ x u⟫_ℂ = ∑ i, ⟪v, φ (shift i x) (a i u)⟫_ℂ := by
  simp only [rightAction, ContinuousLinearMapWOT.ofCLM_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMapWOT.toCLM_apply, inner_sum]

variable [CompleteSpace H]

/-- The right-column action is continuous in the topology of pointwise
weak operator convergence. The column and shifts are fixed. -/
theorem continuous_rightAction (shift : ι → X → X) (a : ι → H →L[ℂ] H) :
    Continuous (rightAction shift a) := by
  refine continuous_pi fun x => ContinuousLinearMapWOT.continuous_iff.mpr fun u v => ?_
  simp_rw [rightAction_inner]
  exact continuous_finsetSum _ fun i _ =>
    ContinuousLinearMapWOT.continuous_inner_apply (continuous_apply (shift i x)) (a i u) v

/-- Concrete range membership is preserved when all inputs and the
column entries take values in the same concrete von Neumann algebra. -/
theorem rightAction_mem (M : VonNeumannAlgebra H) (shift : ι → X → X)
    (a : ι → H →L[ℂ] H) (ha : ∀ i, a i ∈ M)
    (φ : X → H →WOT[ℂ] H) (hφ : ∀ x, (φ x).toCLM ∈ M) (x : X) :
    (rightAction shift a φ x).toCLM ∈ M := by
  change (∑ i, (φ (shift i x)).toCLM * a i) ∈ M
  exact sum_mem fun i _ => mul_mem (hφ (shift i x)) (ha i)

/-- For represented range maps, the pointwise WOT formula agrees exactly
with the continuous-linear-map action used for semigroup composition. -/
theorem rightAction_eq_rightAverage {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]
    (j : P →⋆ₐ[ℂ] A) (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : ι → P)
    (T : A →L[ℂ] P) :
    rightAction (fun i x => x * j (star (a i))) (fun i => ρ (a i))
        (fun x => .ofCLM (ρ (T x))) =
      (fun x => .ofCLM (ρ (rightAverage j a T x))) := by
  funext x
  apply ContinuousLinearMapWOT.toCLM_injective
  simp only [rightAction, ContinuousLinearMapWOT.toCLM_ofCLM, rightAverage_apply, map_sum, map_mul]
  rfl

section Families

variable {τ : Type*} {X' H' : τ → Type*}
variable [∀ t, NormedAddCommGroup (H' t)] [∀ t, InnerProductSpace ℂ (H' t)]
variable [∀ t, CompleteSpace (H' t)]

/-- A common finite-column index type may be used to act continuously
on an arbitrary product of pointwise WOT map spaces. -/
theorem continuous_rightAction_family (shift : ∀ t, ι → X' t → X' t)
    (a : ∀ t, ι → H' t →L[ℂ] H' t) :
    Continuous (fun φ : ∀ t, X' t → H' t →WOT[ℂ] H' t =>
      fun t => rightAction (shift t) (a t) (φ t)) :=
  continuous_pi fun t => (continuous_rightAction (shift t) (a t)).comp (continuous_apply t)

end Families
end ExpectationGap.ColumnAveraging
