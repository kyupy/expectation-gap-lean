import FiniteTraceFromNormalHull
import NormalityFromProjectionDecay
import YeadonProjectionHull
import FiniteCornerUnit
import FiniteCornersHaveNormalTrace

/-! Every geometrically finite concrete corner with a faithful normal
state admits a normal tracial state. The conjugation hull lies in the
predual by the finite projection decay theorem and positive normality;
the weak isometric fixed point theorem then yields a tracial state. -/
noncomputable section
open Set Topology
open scoped ComplexOrder

namespace ExpectationGap.ActualFiniteNormalTrace
open ConcreteVectorState InfiniteProjectionCorner SigmaFiniteProjectionCorner Candidate2AlgebraCorner
open ConcretePredualWeakTopology FiniteTraceFromNormalHull WeakStarStateOrbit
open NormalityFromProjectionDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

theorem exists_normal_trace_of_finite (M : VonNeumannAlgebra H)
    (hm : IsFinite M 1) (hσ : HasFaithfulNormalState M) :
    ∃ τ : M.toStarSubalgebra →P[ℂ] ℂ, (∀ a b, τ (a*b) = τ (b*a)) ∧
      τ 1 = 1 ∧ Candidate2ConcreteNormalJordan.IsUltraweak M τ := by
  obtain ⟨φ,hφ₁,hφ,hfaithful⟩ := hσ
  let f : M.toStarSubalgebra →L[ℂ] ℂ := φ
  let a : WeakDual ℂ M.toStarSubalgebra := StrongDual.toWeakDual f
  have hφN : f ∈ predual M := (mem_predual_iff M f).mpr hφ
  have ha : a ∈ stateSet :=
    ⟨hφ₁,mem_iInter.mpr fun x => φ.map_nonneg (star_mul_self_nonneg x)⟩
  apply exists_trace_of_normal_hull M φ hφ₁
  intro g hg
  have hgS := hull_subset_states ha hg
  have hpos (x : M.toStarSubalgebra) (hx : 0 ≤ x) : 0 ≤ g.toStrongDual x := by
    obtain ⟨y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact mem_iInter.mp hgS.2 y
  let ψ := PositiveContinuousLinearMap.mk₀ g.toStrongDual hpos
  exact normal_of_projection_decay M ψ φ hφ hfaithful (fun S p hp ha hlb =>
    YeadonProjectionHull.tendsto_zero_of_mem_hull M hm f hφN hg p hp ha hlb)

theorem finiteCornersHaveNormalTrace (P : VonNeumannAlgebra H) :
    MixedCornerExpectation.FiniteCornersHaveNormalTrace P := by
  intro q hq hfin hσ
  exact exists_normal_trace_of_finite (corner P q hq) (finite_corner_one P q hq hfin) hσ

end ExpectationGap.ActualFiniteNormalTrace
#print axioms ExpectationGap.ActualFiniteNormalTrace.finiteCornersHaveNormalTrace
