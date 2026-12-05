import BoundedWOTScalarNormality
import WOTCompact

/-!
# From bounded WOT continuity to full normality of represented actions

Bounded WOT continuity on the source unit ball gives ultraweak continuity
of every pulled-back vector coefficient, and of every square-summable
coefficient when the target is a concrete von Neumann algebra.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Candidate2BoundedWOTOperator

open ExpectationGap.ConcreteVectorState ExpectationGap.ConcretePredualDuality
open Candidate2BoundedWOTScalar

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The vector coefficient of a norm-bounded linear operator-valued map. -/
def representedCoefficient (M : VonNeumannAlgebra H)
    (F : M.toStarSubalgebra →L[ℂ] (K →L[ℂ] K)) (x y : K) :
    M.toStarSubalgebra →L[ℂ] ℂ :=
  (innerSL ℂ y).comp ((ContinuousLinearMap.apply ℂ K x).comp F)

/-- In particular, normality of the vector functional attached to a
central vector in an induced representation follows from bounded
operator WOT continuity. -/
theorem continuous_ultraweak_representedCoefficient (M : VonNeumannAlgebra H)
    (F : M.toStarSubalgebra →L[ℂ] (K →L[ℂ] K))
    (hF : Continuous fun X : UnitBall M =>
      ContinuousLinearMapWOT.ofCLM (F (wotToNorm M X.val))) (x y : K) :
    Continuous[ultraweakTopology M, inferInstance]
      (fun X : WOTCarrier M => ⟪y, F (wotToNorm M X) x⟫_ℂ) :=
  continuous_ultraweak_of_wotUnitBall M (representedCoefficient M F x y)
    (ContinuousLinearMapWOT.continuous_inner_apply hF x y).continuousAt

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem summable_norm_mul (x y : SquareSummableVectors K) :
    Summable fun n => ‖x.val n‖ * ‖y.val n‖ := by
  refine Summable.of_norm_bounded ((x.property.add y.property).div_const 2) fun n => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    le_div_iff₀ zero_lt_two]
  simpa only [mul_comm (‖x.val n‖ * ‖y.val n‖) 2, mul_assoc] using
    two_mul_le_add_sq ‖x.val n‖ ‖y.val n‖

/-- A bounded linear map between concrete von Neumann algebras is
ultraweakly continuous if it is WOT-continuous on the norm unit ball.
The output conclusion uses the full concrete ultraweak topologies. -/
theorem continuous_ultraweak_of_wotUnitBall_map (M : VonNeumannAlgebra H)
    (N : VonNeumannAlgebra K) (F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (hF : Continuous fun X : UnitBall M =>
      ContinuousLinearMapWOT.ofCLM (F (wotToNorm M X.val)).val) :
    Continuous[ultraweakTopology M, ultraweakTopology N]
      (fun X : WOTCarrier M => normToWOT N (F (wotToNorm M X))) := by
  suffices hall : ∀ x y : SquareSummableVectors K,
      Continuous[ultraweakTopology M, inferInstance]
        (fun X : WOTCarrier M => ultraweakCoeff N x y (normToWOT N (F (wotToNorm M X)))) by
    let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
    exact (continuous_ultraweak_rng_iff N).mpr hall
  intro x y
  let g n := coefficient N (x.val n) (y.val n)
  have hxy := summable_norm_mul x y
  have hg : Summable g :=
    hxy.of_norm_bounded (fun n => norm_coefficient_le N _ _)
  let f := (∑' n, g n).comp F
  have hf (A : M.toStarSubalgebra) :
      f A = ultraweakCoeff N x y (normToWOT N (F A)) := by
    exact ((ContinuousLinearMap.apply ℂ ℂ (F A)).hasSum hg.hasSum).tsum_eq.symm
  have hEq : (fun X : WOTCarrier M => f (wotToNorm M X)) =
      (fun X => ultraweakCoeff N x y (normToWOT N (F (wotToNorm M X)))) :=
    funext fun X => hf (wotToNorm M X)
  rw [← hEq]
  apply continuous_ultraweak_of_wotUnitBall M f
  simp only [hf]
  apply Continuous.continuousAt
  exact (ExpectationGapWOT.continuousOn_tsum_coefficients x.val y.val hxy ‖F‖).comp_continuous
    hF (fun X => (F.le_opNorm (wotToNorm M X.val)).trans
      (mul_le_of_le_one_right (norm_nonneg F) X.property))

end Candidate2BoundedWOTOperator

#print axioms Candidate2BoundedWOTOperator.continuous_ultraweak_representedCoefficient
#print axioms Candidate2BoundedWOTOperator.continuous_ultraweak_of_wotUnitBall_map
