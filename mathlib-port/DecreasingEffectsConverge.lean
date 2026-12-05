import ConcreteVectorState
import WOTCompact

/-!
# Monotone convergence of concrete effects

Compactness in WOT and closedness of the Loewner-order slices force every
cluster point of a descending effect net to be its represented greatest
lower bound. The eventual-slice formulation works directly for arbitrary
filters. The uniform bound on effects then gives convergence in the
concrete ultraweak topology as well.
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace ExpectationGap.DecreasingEffects

open ExpectationGap.ConcreteVectorState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every lower slice for the Loewner order is WOT closed. -/
theorem isClosed_operator_le (b : H →L[ℂ] H) :
    IsClosed {T : H →WOT[ℂ] H | T.toCLM ≤ b} := by
  have hc : Continuous fun T : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM b - T :=
    continuous_const.sub continuous_id
  convert (ExpectationGapWOT.isClosed_nonnegative (K := H)).preimage hc using 1
  ext T
  change T.toCLM ≤ b ↔ 0 ≤ b - T.toCLM
  exact sub_nonneg.symm

/-- Every upper slice for the Loewner order is WOT closed. -/
theorem isClosed_operator_ge (b : H →L[ℂ] H) :
    IsClosed {T : H →WOT[ℂ] H | b ≤ T.toCLM} := by
  have hc : Continuous fun T : H →WOT[ℂ] H => T - ContinuousLinearMapWOT.ofCLM b :=
    continuous_id.sub continuous_const
  convert (ExpectationGapWOT.isClosed_nonnegative (K := H)).preimage hc using 1
  ext T
  change b ≤ T.toCLM ↔ 0 ≤ T.toCLM - b
  exact sub_nonneg.symm

/-- The eventual lower-slice condition is the filter version of a decreasing net.
The `IsGLB` assumption is in the concrete algebra's own Loewner order. -/
theorem tendsto_ambient_wot_of_isGLB {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    (x : ι → M.toStarSubalgebra) {a : M.toStarSubalgebra}
    (heffect : ∀ᶠ i in l, x i ∈ Icc 0 1) (hdown : ∀ i, ∀ᶠ j in l, x j ≤ x i)
    (hglb : IsGLB (range x) a) :
    Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (x i).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM a.val)) := by
  let S := {T : H →WOT[ℂ] H | T.toCLM ∈ M ∧ 0 ≤ T.toCLM ∧ T.toCLM ≤ 1}
  have hS : IsCompact S := ExpectationGapWOT.isCompact_vonNeumann_Icc_zero M 1
  have he : ∀ᶠ i in l, ContinuousLinearMapWOT.ofCLM (x i).val ∈ S :=
    heffect.mono (fun i hi => ⟨(x i).property, hi.1, hi.2⟩)
  refine hS.tendsto_nhds_of_unique_mapClusterPt he fun T hT hcl => ?_
  let B : M.toStarSubalgebra := ⟨T.toCLM, hT.1⟩
  have hB : B ∈ lowerBounds (range x) := by
    rintro _ ⟨i, rfl⟩
    exact (isClosed_operator_le (x i).val).mem_of_mapClusterPt hcl (hdown i)
  have haB : a ≤ B :=
    (isClosed_operator_ge a.val).mem_of_mapClusterPt hcl <|
      Eventually.of_forall fun i => hglb.1 (mem_range_self i)
  apply ContinuousLinearMapWOT.toCLM_injective
  exact congrArg Subtype.val (le_antisymm (hglb.2 hB) haB)

theorem tendsto_wot_of_isGLB {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    (x : ι → M.toStarSubalgebra) {a : M.toStarSubalgebra}
    (heffect : ∀ᶠ i in l, x i ∈ Icc 0 1) (hdown : ∀ i, ∀ᶠ j in l, x j ≤ x i)
    (hglb : IsGLB (range x) a) :
    Tendsto (fun i => normToWOT M (x i)) l (𝓝 (normToWOT M a)) :=
  tendsto_subtype_rng.mpr (tendsto_ambient_wot_of_isGLB M x heffect hdown hglb)

/-- In particular, a descending filter of effects with greatest lower bound
zero in the concrete algebra converges to zero in the inherited WOT. -/
theorem tendsto_wot_zero_of_isGLB {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    (x : ι → M.toStarSubalgebra)
    (hupper : ∀ᶠ i in l, x i ≤ 1) (hdown : ∀ i, ∀ᶠ j in l, x j ≤ x i)
    (hglb : IsGLB (range x) 0) :
    Tendsto (fun i => normToWOT M (x i)) l (𝓝 (normToWOT M 0)) :=
  tendsto_wot_of_isGLB M x (hupper.mono fun i hi => ⟨hglb.1 (mem_range_self i), hi⟩) hdown hglb

/-- Convergence for the explicit concrete ultraweak topology is entrywise
convergence against all of its square-summable coefficient pairs. -/
theorem tendsto_ultraweak_iff {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    {f : ι → WOTCarrier M} {T : WOTCarrier M} :
    Tendsto f l (@nhds _ (ultraweakTopology M) T) ↔
      ∀ x y : SquareSummableVectors H,
        Tendsto (fun i => ultraweakCoeff M x y (f i)) l (𝓝 (ultraweakCoeff M x y T)) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff,
    Function.comp_def]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem summable_norm_mul (x y : SquareSummableVectors H) :
    Summable (fun n => ‖x.val n‖ * ‖y.val n‖) := by
  refine Summable.of_norm_bounded ((x.property.add y.property).mul_left (2⁻¹ : ℝ))
    (fun n => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← div_eq_inv_mul,
    le_div_iff₀ zero_lt_two]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using two_mul_le_add_sq ‖x.val n‖ ‖y.val n‖

/-- An eventually norm-bounded WOT-convergent filter converges in the
concrete ultraweak topology. The claim does not compare these topologies
on unbounded sets. -/
theorem tendsto_ultraweak_of_wot_of_bounded {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    {f : ι → WOTCarrier M} {T : WOTCarrier M} {r : ℝ}
    (hf : Tendsto f l (𝓝 T)) (hbound : ∀ᶠ i in l, ‖(f i).val.toCLM‖ ≤ r) :
    Tendsto f l (@nhds _ (ultraweakTopology M) T) := by
  apply (tendsto_ultraweak_iff M).mpr
  intro x y
  have h := tendsto_subtype_rng.mp hf
  exact (ExpectationGapWOT.tendsto_iff_tsum_coefficients_of_bounded hbound).mp h
    ℕ x.val y.val (summable_norm_mul x y)

theorem tendsto_ultraweak_of_isGLB {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    (x : ι → M.toStarSubalgebra) {a : M.toStarSubalgebra}
    (heffect : ∀ᶠ i in l, x i ∈ Icc 0 1) (hdown : ∀ i, ∀ᶠ j in l, x j ≤ x i)
    (hglb : IsGLB (range x) a) :
    Tendsto (fun i => normToWOT M (x i)) l (@nhds _ (ultraweakTopology M) (normToWOT M a)) := by
  refine tendsto_ultraweak_of_wot_of_bounded M (r := ‖(1 : H →L[ℂ] H)‖)
    (tendsto_wot_of_isGLB M x heffect hdown hglb) ?_
  exact heffect.mono fun i hi => CStarAlgebra.norm_le_norm_of_le_of_nonneg hi.2 hi.1

theorem tendsto_ultraweak_zero_of_isGLB {ι : Type*} {l : Filter ι} (M : VonNeumannAlgebra H)
    (x : ι → M.toStarSubalgebra)
    (hupper : ∀ᶠ i in l, x i ≤ 1) (hdown : ∀ i, ∀ᶠ j in l, x j ≤ x i)
    (hglb : IsGLB (range x) 0) :
    Tendsto (fun i => normToWOT M (x i)) l (@nhds _ (ultraweakTopology M) (normToWOT M 0)) :=
  tendsto_ultraweak_of_isGLB M x
    (hupper.mono fun i hi => ⟨hglb.1 (mem_range_self i), hi⟩) hdown hglb

/-- The directed-preorder version of monotone convergence for concrete effects;
no countability, σ-finiteness, or sequential-cofinality assumption is made. -/
theorem tendsto_ultraweak_zero_atTop {ι : Type*} [Preorder ι] (M : VonNeumannAlgebra H)
    (x : ι → M.toStarSubalgebra) (hanti : Antitone x)
    (hupper : ∀ i, x i ≤ 1) (hglb : IsGLB (range x) 0) :
    Tendsto (fun i => normToWOT M (x i)) atTop (@nhds _ (ultraweakTopology M) (normToWOT M 0)) :=
  tendsto_ultraweak_zero_of_isGLB M x (Eventually.of_forall hupper)
    (fun i => (eventually_ge_atTop i).mono fun _j hij => hanti hij) hglb

end ExpectationGap.DecreasingEffects
