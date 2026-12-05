import UnitaryDualAction
import ConcretePredualDuality
import ConcreteVectorState

/-! Inner conjugation preserves the algebraic vector coefficient span
and its norm closure, owing to the exact vector-coefficient formula. -/
noncomputable section
open Set
open scoped InnerProductSpace

namespace ExpectationGap.ConcretePredualConjugation
open ExpectationGap.ConcretePredualDuality ExpectationGap.UnitaryDualAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ExpectationGap.ConcreteVectorState.cstarAlgebra

theorem dualAction_coefficient (M : VonNeumannAlgebra H)
    (u : unitary M.toStarSubalgebra) (x y : H) :
    dualAction u (coefficient M x y) =
      coefficient M (u.val.val x) (u.val.val y) := by
  ext T
  rw [dualAction_apply, coefficient_apply, coefficient_apply]
  change ⟪y, (star u.val.val) (T.val (u.val.val x))⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem preserves_span (M : VonNeumannAlgebra H)
    (u : unitary M.toStarSubalgebra) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : f ∈ coefficientSpan M) : dualAction u f ∈ coefficientSpan M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    rw [dualAction_coefficient]
    exact (atom M (u.val.val x) (u.val.val y)).property
  · rw [map_zero]
    exact (coefficientSpan M).zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact (coefficientSpan M).add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact (coefficientSpan M).smul_mem c ha

theorem preserves_predual (M : VonNeumannAlgebra H)
    (u : unitary M.toStarSubalgebra) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : f ∈ (coefficientSpan M).topologicalClosure) :
    dualAction u f ∈ (coefficientSpan M).topologicalClosure := by
  change _ ∈ closure (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ))
  exact closure_mono ((show MapsTo (dualAction u) (coefficientSpan M : Set _) (coefficientSpan M : Set _) from
    fun x hx => preserves_span M u x hx).image_subset)
    ((dualAction u).continuous.continuousOn.image_closure ⟨f,hf,rfl⟩)

end ExpectationGap.ConcretePredualConjugation
#print axioms ExpectationGap.ConcretePredualConjugation.preserves_predual
