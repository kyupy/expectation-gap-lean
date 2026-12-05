import ConcreteVectorState
import HermitianSymmetrization

/-!
# Operations in the concrete ultraweak topology

The domain and range carry the precise topology defined in
`ConcreteVectorState`. A fixed bounded operator sends square-summable vector
families to square-summable vector families. This gives separate continuity
of multiplication, including operator sandwiches on different Hilbert spaces,
and continuity of adjoint, addition, and fixed scalar multiplication.
-/

noncomputable section
open scoped Topology InnerProductSpace

namespace ExpectationGap.UltraweakOperations

open ExpectationGap.ConcreteVectorState

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra

/-- A bounded operator maps a square-summable vector family to another such family. -/
def mapSquareSummable (B : H →L[ℂ] K) (x : SquareSummableVectors H) :
    SquareSummableVectors K :=
  ⟨fun n => B (x.val n), by
    refine Summable.of_norm_bounded (x.property.mul_left (‖B‖ ^ 2)) fun n => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2⟩

/-- The adjoint operation on the carrier of a concrete von Neumann algebra. -/
def starWOT (M : VonNeumannAlgebra H) (T : WOTCarrier M) : WOTCarrier M :=
  normToWOT M (star (wotToNorm M T))

theorem ultraweakCoeff_star (M : VonNeumannAlgebra H) (x y : SquareSummableVectors H)
    (T : WOTCarrier M) :
    ultraweakCoeff M x y (starWOT M T) = star (ultraweakCoeff M y x T) := by
  change (∑' n, ⟪y.val n, (star T.val.toCLM) (x.val n)⟫_ℂ) =
    star (∑' n, ⟪x.val n, T.val (y.val n)⟫_ℂ)
  rw [tsum_star]
  apply tsum_congr
  intro n
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

theorem continuous_ultraweak_star (M : VonNeumannAlgebra H) :
    Continuous[ultraweakTopology M, ultraweakTopology M] (starWOT M) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  apply (continuous_ultraweak_rng_iff M).mpr
  intro x y
  have hc : Continuous (fun T : WOTCarrier M => star (ultraweakCoeff M y x T)) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).comp (continuous_ultraweakCoeff M y x)
  simpa only [Function.comp_def, ultraweakCoeff_star] using hc

/-- The operator sandwich, with actual membership in a possibly different concrete algebra. -/
def sandwichInto (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (B : H →L[ℂ] K)
    (C : K →L[ℂ] H) (hBC : ∀ T ∈ M, B.comp (T.comp C) ∈ P) (T : WOTCarrier M) :
    WOTCarrier P :=
  ⟨ContinuousLinearMapWOT.ofCLM (B.comp (T.val.toCLM.comp C)), hBC _ T.property⟩

theorem ultraweakCoeff_sandwich (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (B : H →L[ℂ] K) (C : K →L[ℂ] H) (hBC : ∀ T ∈ M, B.comp (T.comp C) ∈ P)
    (x y : SquareSummableVectors K) (T : WOTCarrier M) :
    ultraweakCoeff P x y (sandwichInto M P B C hBC T) =
      ultraweakCoeff M (mapSquareSummable C x) (mapSquareSummable B.adjoint y) T := by
  change (∑' n, ⟪y.val n, B (T.val (C (x.val n)))⟫_ℂ) =
    (∑' n, ⟪B.adjoint (y.val n), T.val (C (x.val n))⟫_ℂ)
  simp_rw [ContinuousLinearMap.adjoint_inner_left]

/-- Sandwiching with arbitrary fixed bounded operators, including operators between
different Hilbert spaces, is ultraweakly continuous into any indicated range algebra. -/
theorem continuous_ultraweak_sandwich (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (B : H →L[ℂ] K) (C : K →L[ℂ] H) (hBC : ∀ T ∈ M, B.comp (T.comp C) ∈ P) :
    Continuous[ultraweakTopology M, ultraweakTopology P] (sandwichInto M P B C hBC) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  apply (continuous_ultraweak_rng_iff P).mpr
  intro x y
  simpa only [Function.comp_def, ultraweakCoeff_sandwich] using
    continuous_ultraweakCoeff M (mapSquareSummable C x) (mapSquareSummable B.adjoint y)

theorem continuous_ultraweak_mul_left (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) :
    Continuous[ultraweakTopology M, ultraweakTopology M]
      (fun T : WOTCarrier M => normToWOT M (a * wotToNorm M T)) :=
  continuous_ultraweak_sandwich M M a.val (ContinuousLinearMap.id ℂ H)
    (fun T hT => show a.val * T ∈ M from mul_mem a.property hT)

theorem continuous_ultraweak_mul_right (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) :
    Continuous[ultraweakTopology M, ultraweakTopology M]
      (fun T : WOTCarrier M => normToWOT M (wotToNorm M T * a)) :=
  continuous_ultraweak_sandwich M M (ContinuousLinearMap.id ℂ H) a.val
    (fun T hT => show T * a.val ∈ M from mul_mem hT a.property)

def addWOT (M : VonNeumannAlgebra H) (S T : WOTCarrier M) : WOTCarrier M :=
  normToWOT M (wotToNorm M S + wotToNorm M T)

theorem ultraweakCoeff_add (M : VonNeumannAlgebra H) (x y : SquareSummableVectors H)
    (S T : WOTCarrier M) :
    ultraweakCoeff M x y (addWOT M S T) = ultraweakCoeff M x y S + ultraweakCoeff M x y T := by
  change (∑' n, ⟪y.val n, S.val (x.val n) + T.val (x.val n)⟫_ℂ) =
    (∑' n, ⟪y.val n, S.val (x.val n)⟫_ℂ) + (∑' n, ⟪y.val n, T.val (x.val n)⟫_ℂ)
  have hs : Summable (fun n => ⟪y.val n, S.val (x.val n)⟫_ℂ) :=
    (summable_norm_ultraweakCoeff M x y S).of_norm_bounded (fun _ => le_rfl)
  have ht : Summable (fun n => ⟪y.val n, T.val (x.val n)⟫_ℂ) :=
    (summable_norm_ultraweakCoeff M x y T).of_norm_bounded (fun _ => le_rfl)
  simp only [inner_add_right]
  exact hs.tsum_add ht

theorem continuous_ultraweak_add_of {α : Type*} [TopologicalSpace α] (M : VonNeumannAlgebra H)
    {f g : α → WOTCarrier M} (hf : Continuous[inferInstance, ultraweakTopology M] f)
    (hg : Continuous[inferInstance, ultraweakTopology M] g) :
    Continuous[inferInstance, ultraweakTopology M] (fun a => addWOT M (f a) (g a)) := by
  apply (continuous_ultraweak_rng_iff M).mpr
  intro x y
  have hfc := (continuous_ultraweak_rng_iff M).mp hf x y
  have hgc := (continuous_ultraweak_rng_iff M).mp hg x y
  change Continuous (fun a => ultraweakCoeff M x y (addWOT M (f a) (g a)))
  simp_rw [ultraweakCoeff_add]
  exact hfc.add hgc

/-- Addition is jointly continuous for the product of the two ultraweak topologies. -/
theorem continuous_ultraweak_add (M : VonNeumannAlgebra H) :
    Continuous[@instTopologicalSpaceProd _ _ (ultraweakTopology M) (ultraweakTopology M),
      ultraweakTopology M] (fun a : WOTCarrier M × WOTCarrier M => addWOT M a.1 a.2) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  exact continuous_ultraweak_add_of M continuous_fst continuous_snd

def smulWOT (M : VonNeumannAlgebra H) (z : ℂ) (T : WOTCarrier M) : WOTCarrier M :=
  normToWOT M (z • wotToNorm M T)

theorem ultraweakCoeff_smul (M : VonNeumannAlgebra H) (x y : SquareSummableVectors H)
    (z : ℂ) (T : WOTCarrier M) :
    ultraweakCoeff M x y (smulWOT M z T) = z * ultraweakCoeff M x y T := by
  change (∑' n, ⟪y.val n, z • T.val (x.val n)⟫_ℂ) = z * (∑' n, ⟪y.val n, T.val (x.val n)⟫_ℂ)
  simp_rw [inner_smul_right, tsum_mul_left]

theorem continuous_ultraweak_smul (M : VonNeumannAlgebra H) (z : ℂ) :
    Continuous[ultraweakTopology M, ultraweakTopology M] (smulWOT M z) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  apply (continuous_ultraweak_rng_iff M).mpr
  intro x y
  simpa only [Function.comp_def, ultraweakCoeff_smul] using
    (continuous_ultraweakCoeff M x y).const_mul z

/-- The norm-level Hermitian symmetrization preserves concrete ultraweak continuity. -/
theorem continuous_ultraweak_hermitianPart (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : Continuous[ultraweakTopology M, ultraweakTopology P] (fun X : WOTCarrier M =>
      normToWOT P (T (wotToNorm M X)))) :
    Continuous[ultraweakTopology M, ultraweakTopology P] (fun X : WOTCarrier M =>
      normToWOT P (Candidate2Hermitian.hermitianPart T (wotToNorm M X))) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  let f : WOTCarrier M → WOTCarrier P := fun X => normToWOT P (T (wotToNorm M X))
  have hconj : Continuous[inferInstance, ultraweakTopology P] (starWOT P ∘ f ∘ starWOT M) :=
    @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) (ultraweakTopology P)
      (f ∘ starWOT M) (starWOT P) (continuous_ultraweak_star P)
      (@Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology M) (ultraweakTopology P)
        (starWOT M) f hT (continuous_ultraweak_star M))
  have hsum := continuous_ultraweak_add_of P (f := f) hT hconj
  exact @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) (ultraweakTopology P)
    _ _ (continuous_ultraweak_smul P ((2 : ℂ)⁻¹)) hsum

end ExpectationGap.UltraweakOperations
