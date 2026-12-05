import CentralCarrierCoefficient
import BoundedWOTOperatorNormality
import NormalGNSRange

/-!
# Normality of a central-carrier lift from its literal corner entries

The ambient source and target may act on unrelated Hilbert spaces.  A
bounded linear candidate on the carrier is normal if its matrix entries
along a strongly resolving row have the indicated normal local formula.
The last result needs no continuity of the assembled map as an assumption.
-/

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace Candidate2CentralCarrierNormality

open Candidate2BoundedWOTOperator Candidate2BoundedWOTScalar
open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations

variable {I H K J S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

/-- Finite-cut weak coefficients determine full ultraweak continuity, provided
the cutoffs converge strongly to the support of the output. -/
theorem normal_of_resolving_cuts
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (l : Filter I) [l.NeBot] (q : I → K → K) (z : K →L[ℂ] K)
    (hq : ∀ x, Tendsto (fun i => q i x) l (𝓝 (z x)))
    (hz : ∀ X, z.adjoint.comp ((F X).val.comp z) = (F X).val)
    (hc : ∀ i x y, Continuous (fun X : UnitBall M =>
      ⟪q i y, (F (wotToNorm M X.val)).val (q i x)⟫_ℂ)) :
    Continuous[ultraweakTopology M, ultraweakTopology N]
      (fun X : WOTCarrier M => normToWOT N (F (wotToNorm M X))) := by
  apply continuous_ultraweak_of_wotUnitBall_map
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  apply Candidate2CarrierCoefficient.continuous_coefficient_of_carrier_cuts l
    (fun X : UnitBall M => (F (wotToNorm M X.val)).val) ‖F‖ _ q z hq _ hc
  · intro X
    exact (F.le_opNorm (wotToNorm M X.val)).trans
      (mul_le_of_le_one_right (norm_nonneg F) X.property)
  · intro X x y
    rw [← z.adjoint_inner_right]
    exact congrArg (fun A : K →L[ℂ] K => ⟪y, A x⟫_ℂ) (hz (wotToNorm M X.val))

/-- Full normality from individual normal row entries. The row sum can be
arbitrarily large and resolves a possibly proper carrier projection. -/
theorem normal_of_row_blocks
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (v : I → J →L[ℂ] K) (z : K →L[ℂ] K)
    (hsum : ∀ x, HasSum (fun i => v i ((v i).adjoint x)) (z x))
    (hz : ∀ X, z.adjoint.comp ((F X).val.comp z) = (F X).val)
    (hb : ∀ i j (a b : J), Continuous[ultraweakTopology M, inferInstance]
      (fun X : WOTCarrier M =>
        ⟪b, (v i).adjoint ((F (wotToNorm M X)).val (v j a))⟫_ℂ)) :
    Continuous[ultraweakTopology M, ultraweakTopology N]
      (fun X : WOTCarrier M => normToWOT N (F (wotToNorm M X))) := by
  apply normal_of_resolving_cuts M N F (atTop : Filter (Finset I))
    (fun s x => ∑ i ∈ s, v i ((v i).adjoint x)) z hsum hz
  intro s x y
  simp only [sum_inner, map_sum, inner_sum]
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  have h := @Continuous.comp _ _ _
    inferInstance (ultraweakTopology M) inferInstance _ _
    (hb j i ((v i).adjoint x) ((v j).adjoint y))
    (Candidate2NormalGNS.continuous_ball_to_ultraweak M 1)
  simpa only [Function.comp_def, adjoint_inner_right] using h

/-- The domain row sandwich represents the literal source corner entry. -/
def sourceEntry (M : VonNeumannAlgebra H) (A : VonNeumannAlgebra S)
    (u : I → S →L[ℂ] H)
    (hu : ∀ i j (X : M.toStarSubalgebra),
      (u i).adjoint.comp (X.val.comp (u j)) ∈ A)
    (X : M.toStarSubalgebra) (i j : I) : A.toStarSubalgebra :=
  ⟨(u i).adjoint.comp (X.val.comp (u j)), hu i j X⟩

/-- Normality of the actual amplification: it is enough to identify each row
entry as the value of a single normal local map on the corresponding source
entry. The source membership, output support, and strong row resolution are
algebraic/geometric facts, not additional continuity assumptions. -/
theorem normal_of_local_entries
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (A : VonNeumannAlgebra S) (B : VonNeumannAlgebra J)
    (F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (L : A.toStarSubalgebra →L[ℂ] B.toStarSubalgebra)
    (hL : Continuous[ultraweakTopology A, ultraweakTopology B]
      (fun X : WOTCarrier A => normToWOT B (L (wotToNorm A X))))
    (u : I → S →L[ℂ] H) (v : I → J →L[ℂ] K) (z : K →L[ℂ] K)
    (hu : ∀ i j (X : M.toStarSubalgebra),
      (u i).adjoint.comp (X.val.comp (u j)) ∈ A)
    (hsum : ∀ x, HasSum (fun i => v i ((v i).adjoint x)) (z x))
    (hz : ∀ X, z.adjoint.comp ((F X).val.comp z) = (F X).val)
    (hentry : ∀ X i j, (v i).adjoint.comp ((F X).val.comp (v j)) =
      (L (sourceEntry M A u hu X i j)).val) :
    Continuous[ultraweakTopology M, ultraweakTopology N]
      (fun X : WOTCarrier M => normToWOT N (F (wotToNorm M X))) := by
  apply normal_of_row_blocks M N F v z hsum hz
  intro i j a b
  let m : ∀ T ∈ M, (u i).adjoint.comp (T.comp (u j)) ∈ A :=
    fun T hT => hu i j ⟨T, hT⟩
  have hs := continuous_ultraweak_sandwich M A (u i).adjoint (u j) m
  have hh := @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology A)
    (ultraweakTopology B) _ _ hL hs
  have hh' := @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology B)
    inferInstance _ _ (continuous_ultraweak_to_ambient_wot B) hh
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  have hfin := ContinuousLinearMapWOT.continuous_inner_apply hh' a b
  change Continuous[ultraweakTopology M, inferInstance]
    (fun X : WOTCarrier M => ⟪b, ((v i).adjoint.comp
      ((F (wotToNorm M X)).val.comp (v j))) a⟫_ℂ)
  simp only [hentry]
  exact hfin

end Candidate2CentralCarrierNormality

#print axioms Candidate2CentralCarrierNormality.normal_of_resolving_cuts
#print axioms Candidate2CentralCarrierNormality.normal_of_row_blocks
#print axioms Candidate2CentralCarrierNormality.normal_of_local_entries
