import ScalarStateWitness
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Concrete vector states and an ultraweakly continuous upper witness

We use the ambient operator norm and the ambient Loewner order on the
concrete algebra. The weak operator topology is kept on a separate copy
so that norm-continuous linear maps still have their ordinary operator norm.
We also construct the concrete ultraweak topology from summable vector
coefficients and prove continuity for the scalar-unit tester in that topology.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder Topology

namespace ExpectationGap.ConcreteVectorState

open ExpectationGap.Statement

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The carrier of a concrete von Neumann algebra with its inherited WOT. -/
abbrev WOTCarrier (M : VonNeumannAlgebra H) :=
  {T : H →WOT[ℂ] H // T.toCLM ∈ M}

/-- Return to the same operators with the ambient norm topology. -/
def wotToNorm (M : VonNeumannAlgebra H) (T : WOTCarrier M) : M.toStarSubalgebra :=
  ⟨T.val.toCLM, T.property⟩

/-- Regard a represented operator as an element of the algebra's WOT carrier. -/
def normToWOT (M : VonNeumannAlgebra H) (T : M.toStarSubalgebra) : WOTCarrier M :=
  ⟨ContinuousLinearMapWOT.ofCLM T.val, T.property⟩

/-- A concrete von Neumann algebra is norm closed, by its double commutant description. -/
theorem isClosed_toStarSubalgebra (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [M.coe_toStarSubalgebra, ← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- The concrete algebra with its inherited norm, star and unit. -/
@[instance_reducible]
def cstarAlgebra (M : VonNeumannAlgebra H) : CStarAlgebra M.toStarSubalgebra :=
  StarSubalgebra.cstarAlgebra _ (h_closed := isClosed_toStarSubalgebra M)

attribute [local instance] cstarAlgebra

/-- The bounded vector coefficient, in Mathlib's second-variable-linear convention. -/
def vectorFunctional (M : VonNeumannAlgebra H) (ξ : H) : M.toStarSubalgebra →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp ((ContinuousLinearMap.apply ℂ H ξ).comp
    ⟨M.toStarSubalgebra.subtype.toLinearMap, continuous_subtype_val⟩)

@[simp] theorem vectorFunctional_apply (M : VonNeumannAlgebra H) (ξ : H)
    (T : M.toStarSubalgebra) : vectorFunctional M ξ T = ⟪ξ, T.val ξ⟫_ℂ := rfl

/-- Positivity uses the inherited Loewner order, without equating the two topologies. -/
def positiveVectorFunctional (M : VonNeumannAlgebra H) (ξ : H) :
    M.toStarSubalgebra →P[ℂ] ℂ where
  __ := vectorFunctional M ξ
  monotone' := by
    intro S T h
    change vectorFunctional M ξ S ≤ vectorFunctional M ξ T
    apply sub_nonneg.mp
    rw [← map_sub]
    change 0 ≤ ⟪ξ, (T.val - S.val) ξ⟫_ℂ
    have hST : S.val ≤ T.val := h
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hST)).inner_nonneg_right ξ

@[simp] theorem positiveVectorFunctional_toContinuousLinearMap (M : VonNeumannAlgebra H) (ξ : H) :
    (positiveVectorFunctional M ξ : M.toStarSubalgebra →L[ℂ] ℂ) = vectorFunctional M ξ := rfl

theorem vectorFunctional_one (M : VonNeumannAlgebra H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    vectorFunctional M ξ 1 = 1 := by
  change ⟪ξ, ξ⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K, hξ]

theorem norm_vectorFunctional_le (M : VonNeumannAlgebra H) (ξ : H) :
    ‖vectorFunctional M ξ‖ ≤ ‖ξ‖ * ‖ξ‖ := by
  refine (vectorFunctional M ξ).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun T => ?_
  rw [vectorFunctional_apply]
  calc
    ‖⟪ξ, T.val ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖T.val ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖T.val‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (T.val.le_opNorm ξ) (norm_nonneg _)
    _ = (‖ξ‖ * ‖ξ‖) * ‖T‖ := by
      change _ = (‖ξ‖ * ‖ξ‖) * ‖T.val‖
      ac_rfl

theorem norm_vectorFunctional (M : VonNeumannAlgebra H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    ‖vectorFunctional M ξ‖ = 1 := by
  apply le_antisymm (by simpa only [hξ, one_mul] using norm_vectorFunctional_le M ξ)
  have h := (vectorFunctional M ξ).le_opNorm (1 : M.toStarSubalgebra)
  rw [vectorFunctional_one M hξ, norm_one] at h
  have hunit : ‖(1 : M.toStarSubalgebra)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hunit)

/-- On the WOT carrier the same bounded functional is a continuous vector coefficient. -/
theorem continuous_vectorFunctional_wot (M : VonNeumannAlgebra H) (ξ : H) :
    Continuous (fun T : WOTCarrier M => vectorFunctional M ξ (wotToNorm M T)) := by
  have h : Continuous (fun T : H →WOT[ℂ] H => ⟪ξ, T ξ⟫_ℂ) :=
    ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ ξ
  exact h.comp continuous_subtype_val

omit [CompleteSpace H] in
private theorem exists_unitVector [Nontrivial H] : ∃ ξ : H, ‖ξ‖ = 1 := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  exact ⟨(‖ξ‖⁻¹ : ℂ) • ξ, norm_smul_inv_norm hξ⟩

theorem exists_positive_vectorState [Nontrivial H] (M : VonNeumannAlgebra H) :
    ∃ φ : M.toStarSubalgebra →P[ℂ] ℂ,
      ‖(φ : M.toStarSubalgebra →L[ℂ] ℂ)‖ = 1 ∧ φ 1 = 1 ∧
      Continuous (fun T : WOTCarrier M => φ (wotToNorm M T)) := by
  obtain ⟨ξ, hξ⟩ := exists_unitVector (H := H)
  exact ⟨positiveVectorFunctional M ξ, norm_vectorFunctional M hξ, vectorFunctional_one M hξ,
    continuous_vectorFunctional_wot M ξ⟩

/-- Each test coefficient of the scalar-unit tester is a fixed complex multiple of a
source vector coefficient, so the tester is WOT-to-WOT continuous. -/
theorem continuous_scalarUnitTester_wot (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (ξ : H) :
    Continuous (fun T : WOTCarrier M =>
      normToWOT P (scalarUnitTester (vectorFunctional M ξ) (wotToNorm M T))) := by
  apply Continuous.subtype_mk
  rw [ContinuousLinearMapWOT.continuous_iff]
  intro x y
  change Continuous (fun T : WOTCarrier M =>
    ⟪y, (vectorFunctional M ξ (wotToNorm M T)) • x⟫_ℂ)
  simpa only [inner_smul_right] using (continuous_vectorFunctional_wot M ξ).mul_const ⟪y, x⟫_ℂ

/-- The operator-defect upper witness for a concrete inclusion can be taken WOT continuous. -/
theorem exists_wot_upperWitness [Nontrivial H] (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : Function.Injective j) :
    ∃ T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      boundedUnital T ∧ ‖T‖ ≤ 1 ∧ opDefect j hj T ≤ 2 ∧
      Continuous (fun S : WOTCarrier M => normToWOT P (T (wotToNorm M S))) := by
  obtain ⟨ξ, hξ⟩ := exists_unitVector (H := H)
  have hn := (norm_vectorFunctional M hξ).le
  exact ⟨scalarUnitTester (vectorFunctional M ξ),
    scalarUnitTester_boundedUnital _ (vectorFunctional_one M hξ),
    scalarUnitTester_norm_le_one _ hn, scalarUnitTester_opDefect_le_two j hj _ hn,
    continuous_scalarUnitTester_wot M P ξ⟩

/-! ## The concrete ultraweak topology -/

/-- The two input sequences for an ultraweak test are square summable. -/
abbrev SquareSummableVectors (H : Type*) [Norm H] :=
  {x : ℕ → H // Summable (fun n => ‖x n‖ ^ 2)}

/-- An ultraweak coefficient is an absolutely convergent sum of vector coefficients. -/
def ultraweakCoeff (M : VonNeumannAlgebra H) (x y : SquareSummableVectors H) (T : WOTCarrier M) :
    ℂ :=
  ∑' n, ⟪y.val n, T.val (x.val n)⟫_ℂ

theorem summable_norm_ultraweakCoeff (M : VonNeumannAlgebra H)
    (x y : SquareSummableVectors H) (T : WOTCarrier M) :
    Summable (fun n => ‖⟪y.val n, T.val (x.val n)⟫_ℂ‖) := by
  refine Summable.of_norm_bounded
    ((y.property.add x.property).mul_left (‖T.val.toCLM‖ / 2)) (fun n => ?_)
  rw [norm_norm]
  calc
    ‖⟪y.val n, T.val (x.val n)⟫_ℂ‖ ≤ ‖y.val n‖ * ‖T.val (x.val n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y.val n‖ * (‖T.val.toCLM‖ * ‖x.val n‖) :=
      mul_le_mul_of_nonneg_left (T.val.toCLM.le_opNorm _) (norm_nonneg _)
    _ = ‖T.val.toCLM‖ * (‖y.val n‖ * ‖x.val n‖) := mul_left_comm _ _ _
    _ ≤ ‖T.val.toCLM‖ * ((‖y.val n‖ ^ 2 + ‖x.val n‖ ^ 2) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [le_div_iff₀ zero_lt_two]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using two_mul_le_add_sq ‖y.val n‖ ‖x.val n‖
    _ = (‖T.val.toCLM‖ / 2) * (‖y.val n‖ ^ 2 + ‖x.val n‖ ^ 2) := by
      simp only [div_eq_mul_inv]
      ac_rfl

/-- The concrete ultraweak topology, given by all square-summable coefficient pairs.
It is a named topology on the same carrier, not a replacement for the WOT instance. -/
@[instance_reducible]
def ultraweakTopology (M : VonNeumannAlgebra H) : TopologicalSpace (WOTCarrier M) :=
  ⨅ x : SquareSummableVectors H, ⨅ y : SquareSummableVectors H,
    TopologicalSpace.induced (ultraweakCoeff M x y) inferInstance

theorem continuous_ultraweakCoeff (M : VonNeumannAlgebra H) (x y : SquareSummableVectors H) :
    Continuous[ultraweakTopology M, inferInstance] (ultraweakCoeff M x y) := by
  unfold ultraweakTopology
  exact continuous_iInf_dom (i := x) (continuous_iInf_dom (i := y) continuous_induced_dom)

theorem continuous_ultraweak_rng_iff {α : Type*} [TopologicalSpace α]
    (M : VonNeumannAlgebra H) {f : α → WOTCarrier M} :
    Continuous[inferInstance, ultraweakTopology M] f ↔
      ∀ x y : SquareSummableVectors H, Continuous (ultraweakCoeff M x y ∘ f) := by
  unfold ultraweakTopology
  constructor
  · intro h x y
    exact continuous_induced_rng.mp (continuous_iInf_rng.mp (continuous_iInf_rng.mp h x) y)
  · intro h
    exact continuous_iInf_rng.mpr fun x =>
      continuous_iInf_rng.mpr fun y => continuous_induced_rng.mpr (h x y)

private def singleVector (ξ : H) : SquareSummableVectors H :=
  ⟨fun n => if n = 0 then ξ else 0, summable_of_ne_finset_zero (s := {0}) (fun n hn => by
    have hne : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    simp [hne])⟩

private theorem ultraweakCoeff_single (M : VonNeumannAlgebra H) (x y : H) (T : WOTCarrier M) :
    ultraweakCoeff M (singleVector x) (singleVector y) T = ⟪y, T.val x⟫_ℂ := by
  unfold ultraweakCoeff
  rw [tsum_eq_single 0]
  · simp [singleVector]
  · intro n hn
    simp [singleVector, hn]

/-- Ultraweak continuity implies WOT continuity of the inclusion into the ambient space.
No equality between the two topologies is used. -/
theorem continuous_ultraweak_to_ambient_wot (M : VonNeumannAlgebra H) :
    Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => T.val) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  have he : ultraweakCoeff M (singleVector x) (singleVector y) =
      (fun T : WOTCarrier M => ⟪y, T.val x⟫_ℂ) := funext (ultraweakCoeff_single M x y)
  rw [← he]
  exact continuous_ultraweakCoeff M (singleVector x) (singleVector y)

theorem continuous_ultraweak_to_wot (M : VonNeumannAlgebra H) :
    Continuous[ultraweakTopology M, inferInstance] (id : WOTCarrier M → WOTCarrier M) :=
  @Continuous.subtype_mk _ _ inferInstance (ultraweakTopology M) _ _
    (continuous_ultraweak_to_ambient_wot M) (fun T => T.property)

theorem continuous_vectorFunctional_ultraweak (M : VonNeumannAlgebra H) (ξ : H) :
    Continuous[ultraweakTopology M, inferInstance]
      (fun T : WOTCarrier M => vectorFunctional M ξ (wotToNorm M T)) :=
  @Continuous.comp _ _ _ (ultraweakTopology M) inferInstance inferInstance
    (id : WOTCarrier M → WOTCarrier M) (fun T => vectorFunctional M ξ (wotToNorm M T))
    (continuous_vectorFunctional_wot M ξ) (continuous_ultraweak_to_wot M)

/-- Each summable coefficient of this tester is one source vector coefficient times a
fixed scalar. The result is stronger than WOT-to-WOT continuity for this particular map. -/
theorem continuous_scalarUnitTester_wot_to_ultraweak (M : VonNeumannAlgebra H)
    (P : VonNeumannAlgebra K) (ξ : H) :
    Continuous[inferInstance, ultraweakTopology P] (fun T : WOTCarrier M =>
      normToWOT P (scalarUnitTester (vectorFunctional M ξ) (wotToNorm M T))) := by
  apply (continuous_ultraweak_rng_iff P).mpr
  intro x y
  change Continuous (fun T : WOTCarrier M => ∑' n,
    ⟪y.val n, (vectorFunctional M ξ (wotToNorm M T)) • x.val n⟫_ℂ)
  simp_rw [inner_smul_right, tsum_mul_left]
  exact (continuous_vectorFunctional_wot M ξ).mul_const _

theorem continuous_scalarUnitTester_ultraweak (M : VonNeumannAlgebra H)
    (P : VonNeumannAlgebra K) (ξ : H) :
    Continuous[ultraweakTopology M, ultraweakTopology P] (fun T : WOTCarrier M =>
      normToWOT P (scalarUnitTester (vectorFunctional M ξ) (wotToNorm M T))) :=
  @Continuous.comp _ _ _ (ultraweakTopology M) inferInstance (ultraweakTopology P) _ _
    (continuous_scalarUnitTester_wot_to_ultraweak M P ξ) (continuous_ultraweak_to_wot M)

/-- In the concrete ultraweak topologies the upper witness is genuinely normal. -/
theorem exists_ultraweak_upperWitness [Nontrivial H]
    (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : Function.Injective j) :
    ∃ T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      boundedUnital T ∧ ‖T‖ ≤ 1 ∧ opDefect j hj T ≤ 2 ∧
      Continuous[ultraweakTopology M, ultraweakTopology P]
        (fun S : WOTCarrier M => normToWOT P (T (wotToNorm M S))) := by
  obtain ⟨ξ, hξ⟩ := exists_unitVector (H := H)
  have hn := (norm_vectorFunctional M hξ).le
  exact ⟨scalarUnitTester (vectorFunctional M ξ),
    scalarUnitTester_boundedUnital _ (vectorFunctional_one M hξ),
    scalarUnitTester_norm_le_one _ hn, scalarUnitTester_opDefect_le_two j hj _ hn,
    continuous_scalarUnitTester_ultraweak M P ξ⟩

end ExpectationGap.ConcreteVectorState
