import ScalarJordanExistence
import NormalJordanCompression
import NormalizeNormalExpectation
import DecreasingEffectsConverge
import SupportPowers

/-!
# Normal scalar Jordan decomposition on a concrete von Neumann algebra

The effect interval is compact in the concrete weak operator topology.
Bounded WOT convergence there is ultraweak convergence, so any
ultraweakly continuous functional attains its real maximum on effects.
Its genuine C*-Jordan pieces are compressions at a maximizing effect
and its complement, hence are ultraweakly continuous.
-/

noncomputable section
open Filter Set
open scoped ComplexOrder InnerProductSpace Topology

namespace Candidate2ConcreteNormalJordan

open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations
open ExpectationGap.DecreasingEffects
open Candidate2ScalarJordan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- The indicated scalar map is continuous for the genuine concrete ultraweak topology. -/
def IsUltraweak (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra → ℂ) : Prop :=
  Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M ↦ f (wotToNorm M T))

/-- The effects use the inherited operator order, on the carrier with WOT. -/
def effectsWOT (M : VonNeumannAlgebra H) : Set (WOTCarrier M) :=
  {T | 0 ≤ T.val.toCLM ∧ T.val.toCLM ≤ 1}

/-- The genuine effect interval is WOT compact. -/
theorem isCompact_effectsWOT (M : VonNeumannAlgebra H) : IsCompact (effectsWOT M) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq : Subtype.val '' effectsWOT M =
      {T : H →WOT[ℂ] H | T.toCLM ∈ M ∧ 0 ≤ T.toCLM ∧ T.toCLM ≤ 1} := by
    ext T
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S.property, hS⟩
    · rintro ⟨hM, hT⟩
      exact ⟨⟨T, hM⟩, hT, rfl⟩
  rw [hEq]
  exact ExpectationGapWOT.isCompact_vonNeumann_Icc_zero M 1

/-- Ultraweak continuity gives WOT continuity on the bounded effect set. -/
theorem continuousOn_effectsWOT (M : VonNeumannAlgebra H) {f : M.toStarSubalgebra → ℂ}
    (hf : IsUltraweak M f) :
    ContinuousOn (fun T : WOTCarrier M ↦ f (wotToNorm M T)) (effectsWOT M) := by
  intro T hT
  have hs : effectsWOT M ∈ 𝓝[effectsWOT M] T := self_mem_nhdsWithin
  have hbound : ∀ᶠ X in 𝓝[effectsWOT M] T, ‖X.val.toCLM‖ ≤ 1 :=
    Filter.mem_of_superset hs fun X hX ↦
      (CStarAlgebra.norm_le_one_iff_of_nonneg X.val.toCLM hX.1).mpr hX.2
  have hwot : Tendsto (id : WOTCarrier M → WOTCarrier M) (𝓝[effectsWOT M] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have huw := tendsto_ultraweak_of_wot_of_bounded M hwot hbound
  exact (@Continuous.tendsto _ _ (ultraweakTopology M) inferInstance _ hf T).comp huw

/-- No explicit vector-series representation of the scalar map is needed
to attain its real maximum on effects. -/
theorem exists_maximizer_of_ultraweak (M : VonNeumannAlgebra H) {f : M.toStarSubalgebra → ℂ}
    (hf : IsUltraweak M f) :
    ∃ e : M.toStarSubalgebra, 0 ≤ e ∧ e ≤ 1 ∧
      ∀ x : M.toStarSubalgebra, 0 ≤ x → x ≤ 1 → (f x).re ≤ (f e).re := by
  have hne : (effectsWOT M).Nonempty := ⟨normToWOT M 0, le_rfl, zero_le_one⟩
  have hcont := Complex.continuous_re.comp_continuousOn (continuousOn_effectsWOT M hf)
  obtain ⟨T, hT, hmax⟩ := (isCompact_effectsWOT M).exists_isMaxOn hne hcont
  refine ⟨wotToNorm M T, hT.1, hT.2, ?_⟩
  intro x hx0 hx1
  exact hmax (show normToWOT M x ∈ effectsWOT M from ⟨hx0, hx1⟩)

/-- A fixed two-sided norm-level compression preserves concrete ultraweak continuity. -/
theorem isUltraweak_compress (M : VonNeumannAlgebra H) {f : M.toStarSubalgebra → ℂ}
    (hf : IsUltraweak M f) (a : M.toStarSubalgebra) :
    IsUltraweak M (fun x ↦ f (a * x * a)) := by
  let S := ultraweakTopology M
  let g : WOTCarrier M → WOTCarrier M := fun T ↦ normToWOT M (a * wotToNorm M T)
  let h : WOTCarrier M → WOTCarrier M := fun T ↦ normToWOT M (wotToNorm M T * a)
  have hg : Continuous[S, S] g := continuous_ultraweak_mul_left M a
  have hh : Continuous[S, S] h := continuous_ultraweak_mul_right M a
  exact @Continuous.comp _ _ _ S S inferInstance (h ∘ g) _ hf
    (@Continuous.comp _ _ _ S S S g h hh hg)

/-- Compressing a bounded scalar Jordan decomposition at a maximizing
effect constructs positive, norm-additive, ultraweakly continuous pieces.
The effect is a cut for both pieces; a projection can be obtained from it. -/
theorem exists_ultraweak_jordan (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ∀ x : M.toStarSubalgebra, f (star x) = star (f x))
    (hn : IsUltraweak M f) :
    ∃ (p m : M.toStarSubalgebra →P[ℂ] ℂ) (e : M.toStarSubalgebra),
      (∀ x : M.toStarSubalgebra, f x = p x - m x) ∧
      (p 1).re + (m 1).re = ‖f‖ ∧
      ‖(p : M.toStarSubalgebra →L[ℂ] ℂ)‖ + ‖(m : M.toStarSubalgebra →L[ℂ] ℂ)‖ = ‖f‖ ∧
      IsUltraweak M p ∧ IsUltraweak M m ∧ 0 ≤ e ∧ e ≤ 1 ∧
      p (1 - e) = 0 ∧ m e = 0 ∧
      (∀ x : M.toStarSubalgebra, p x = f (e * x * e)) ∧
      (∀ x : M.toStarSubalgebra, m x = -f ((1 - e) * x * (1 - e))) := by
  obtain ⟨p, m, hs, hm, hnrm, hnear, _⟩ := exists_jordan_split_with_near_effects f hf
  obtain ⟨e, he0, he1, hemax⟩ := exists_maximizer_of_ultraweak M hn
  obtain ⟨hp, hme, hpc, hmc⟩ := ExpectationGapCompression.compression_of_maximizing_effect
    f p.toPositiveLinearMap m.toPositiveLinearMap hs e he0 he1 hemax hnear
  have hpN : IsUltraweak M p := by
    have hc : ⇑p = fun x ↦ f (e * x * e) := funext fun x ↦ (hpc x).symm
    rw [hc]
    exact isUltraweak_compress M hn e
  have hmN : IsUltraweak M m := by
    have hc : ⇑m = fun x ↦ -f ((1 - e) * x * (1 - e)) := funext fun x ↦ (hmc x).symm
    rw [hc]
    let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
    have ht : Continuous (fun T : WOTCarrier M ↦ f ((1 - e) * wotToNorm M T * (1 - e))) :=
      isUltraweak_compress M hn (1 - e)
    exact ht.neg
  exact ⟨p, m, e, hs, hm, hnrm, hpN, hmN, he0, he1, hp, hme,
    fun x ↦ (hpc x).symm, fun x ↦ (hmc x).symm⟩

/-- The actual projection onto the (1)-eigenspace of an effect. -/
def fixedCut (M : VonNeumannAlgebra H) (e : M.toStarSubalgebra) : M.toStarSubalgebra :=
  ⟨Candidate2Support.fixedProjection e.val, Candidate2Support.fixedProjection_mem M e.property⟩

theorem fixedCut_isStarProjection (M : VonNeumannAlgebra H) (e : M.toStarSubalgebra) :
    IsStarProjection (fixedCut M e) := by
  obtain ⟨hh, hs⟩ := isStarProjection_iff'.mp (Candidate2Support.isStarProjection_fixedProjection e.val)
  exact isStarProjection_iff'.mpr ⟨Subtype.ext hh, Subtype.ext hs⟩

/-- Powers converge to the fixed cut ultraweakly. This is bounded
strong-to-weak operator convergence followed by the uniform tail estimate. -/
theorem tendsto_powers_ultraweak (M : VonNeumannAlgebra H) (e : M.toStarSubalgebra)
    (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    Tendsto (fun n : ℕ ↦ normToWOT M (e ^ n)) atTop
      (@nhds _ (ultraweakTopology M) (normToWOT M (fixedCut M e))) := by
  have h0' : 0 ≤ e.val := h0
  have h1' : e.val ≤ 1 := h1
  have hw : Tendsto (fun n : ℕ ↦ normToWOT M (e ^ n)) atTop
      (𝓝 (normToWOT M (fixedCut M e))) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact tendsto_const_nhds.inner (Candidate2Support.powers_apply_tendsto e.val h0' h1' x)
  have he : ‖e.val‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0').mpr h1'
  refine tendsto_ultraweak_of_wot_of_bounded M (r := 1) hw (Filter.Eventually.of_forall fun n ↦ ?_)
  change ‖e.val ^ n‖ ≤ 1
  induction n with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ ‖e.val ^ n‖ * ‖e.val‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih he (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _

/-- The cut may be replaced by its (1)-eigenspace projection while
retaining the exact positive and negative annihilation conditions. -/
theorem fixedCut_null_pair (M : VonNeumannAlgebra H) (p m : M.toStarSubalgebra →P[ℂ] ℂ)
    (hpN : IsUltraweak M p) (hmN : IsUltraweak M m) (e : M.toStarSubalgebra)
    (h0 : 0 ≤ e) (h1 : e ≤ 1) (hp : p (1 - e) = 0) (hm : m e = 0) :
    p (1 - fixedCut M e) = 0 ∧ m (fixedCut M e) = 0 := by
  have hpL := (ExpectationGapCompression.null_effect_mul p.toPositiveLinearMap
    (sub_nonneg.mpr h1) (sub_le_self _ h0) hp).1
  have hmL := (ExpectationGapCompression.null_effect_mul m.toPositiveLinearMap h0 h1 hm).1
  have hpPow (n : ℕ) : p (e ^ n) = p 1 := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      have h := hpL (e ^ n)
      change p ((1 - e) * e ^ n) = 0 at h
      rw [sub_mul, one_mul, map_sub, sub_eq_zero, ← pow_succ'] at h
      exact h.symm.trans ih
  have hmPow (n : ℕ) : m (e ^ (n + 1)) = 0 := by
    rw [pow_succ']
    exact hmL _
  let S := ultraweakTopology M
  let q := fixedCut M e
  have ht : Tendsto (fun n : ℕ ↦ normToWOT M (e ^ (n + 1))) atTop
      (@nhds _ S (normToWOT M q)) :=
    (tendsto_powers_ultraweak M e h0 h1).comp (tendsto_add_atTop_nat 1)
  have hpT : Tendsto (fun n : ℕ ↦ p (e ^ (n + 1))) atTop (𝓝 (p q)) :=
    (@Continuous.tendsto _ _ S inferInstance (fun T ↦ p (wotToNorm M T)) hpN (normToWOT M q)).comp ht
  have hmT : Tendsto (fun n : ℕ ↦ m (e ^ (n + 1))) atTop (𝓝 (m q)) :=
    (@Continuous.tendsto _ _ S inferInstance (fun T ↦ m (wotToNorm M T)) hmN (normToWOT M q)).comp ht
  have hp0 : Tendsto (fun n : ℕ ↦ p (e ^ (n + 1))) atTop (𝓝 (p 1)) := by
    simp only [hpPow]
    exact tendsto_const_nhds
  have hm0 : Tendsto (fun n : ℕ ↦ m (e ^ (n + 1))) atTop (𝓝 0) := by
    simp only [hmPow]
    exact tendsto_const_nhds
  have hpval : p (fixedCut M e) = p 1 := tendsto_nhds_unique hpT hp0
  have hmval : m (fixedCut M e) = 0 := tendsto_nhds_unique hmT hm0
  exact ⟨by rw [map_sub, hpval, sub_self], hmval⟩

/-- Genuine scalar normal Jordan pieces with an actual star projection
as their common cut. Its complement is the negative cut required for
signed refinement. No least-support claim is needed. -/
theorem exists_ultraweak_jordan_projection (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ∀ x : M.toStarSubalgebra, f (star x) = star (f x)) (hn : IsUltraweak M f) :
    ∃ (p m : M.toStarSubalgebra →P[ℂ] ℂ) (q : M.toStarSubalgebra),
      (∀ x : M.toStarSubalgebra, f x = p x - m x) ∧
      (p 1).re + (m 1).re = ‖f‖ ∧
      ‖(p : M.toStarSubalgebra →L[ℂ] ℂ)‖ + ‖(m : M.toStarSubalgebra →L[ℂ] ℂ)‖ = ‖f‖ ∧
      IsUltraweak M p ∧ IsUltraweak M m ∧ IsStarProjection q ∧ p (1 - q) = 0 ∧ m q = 0 := by
  obtain ⟨p, m, e, hs, hmass, hnorm, hpN, hmN, h0, h1, hp, hm, _, _⟩ :=
    exists_ultraweak_jordan M f hf hn
  obtain ⟨hp', hm'⟩ := fixedCut_null_pair M p m hpN hmN e h0 h1 hp hm
  exact ⟨p, m, fixedCut M e, hs, hmass, hnorm, hpN, hmN, fixedCut_isStarProjection M e, hp', hm'⟩

end Candidate2ConcreteNormalJordan
