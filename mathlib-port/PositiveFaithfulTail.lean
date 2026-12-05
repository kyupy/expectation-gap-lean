import DecreasingEffectsConverge
import NormalizeNormalExpectation
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Algebra.Order.Star.Conjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Saturating CFC and monotone suprema for the faithful tail argument

The bounded transform of a positive operator is `a ↦ 1 - (1+a)⁻¹`.
The individual functional-calculus inequalities and concrete monotone
suprema are proved separately from applications to normality.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace ExpectationGap.PositiveFaithfulTail

section Saturation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def satScalar (t : ℝ) : ℝ := 1 - (1 + t)⁻¹

/-- An order-preserving bounded transform of nonnegative elements. -/
def saturate (a : A) : A := cfcₙ satScalar a

theorem saturate_monotoneOn : MonotoneOn (saturate (A := A)) (Ici 0) :=
  CFC.monotoneOn_one_sub_one_add_inv_real

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] theorem saturate_zero : saturate (0 : A) = 0 := cfcₙ_apply_zero (f := satScalar)

private theorem satScalar_eq_div {t : ℝ} (ht : 0 ≤ t) : satScalar t = t / (1 + t) := by
  unfold satScalar
  field_simp
  ring

private theorem satScalar_continuousOn {a : A} (ha : 0 ≤ a) :
    ContinuousOn satScalar (quasispectrum ℝ a) := by
  unfold satScalar
  refine continuousOn_const.sub ((continuousOn_const.add continuousOn_id).inv₀ (fun t ht => ?_))
  have ht₀ := quasispectrum_nonneg_of_nonneg a ha t ht
  change (1 : ℝ) + t ≠ 0
  linarith

private theorem saturate_eq_cfc {a : A} (ha : 0 ≤ a) : saturate a = cfc satScalar a :=
  cfcₙ_eq_cfc (satScalar_continuousOn ha) (by simp [satScalar])

theorem saturate_nonneg {a : A} (ha : 0 ≤ a) : 0 ≤ saturate a := by
  rw [saturate_eq_cfc ha]
  refine cfc_nonneg (fun t ht => ?_)
  have ht₀ := spectrum_nonneg_of_nonneg ha ht
  rw [satScalar_eq_div ht₀]
  exact div_nonneg ht₀ (by linarith)

theorem saturate_le_one {a : A} (ha : 0 ≤ a) : saturate a ≤ 1 := by
  rw [saturate_eq_cfc ha]
  apply cfc_le_one
  intro t ht
  have ht₀ := spectrum_nonneg_of_nonneg ha ht
  unfold satScalar
  exact sub_le_self _ (inv_nonneg.mpr (by linarith))

theorem saturate_le_self {a : A} (ha : 0 ≤ a) : saturate a ≤ a := by
  rw [saturate_eq_cfc ha]
  calc
    cfc satScalar a ≤ cfc (id : ℝ → ℝ) a := by
      refine cfc_mono (fun t ht => ?_)
        ((satScalar_continuousOn ha).mono (spectrum_subset_quasispectrum ℝ a)) continuousOn_id
      have ht₀ := spectrum_nonneg_of_nonneg ha ht
      rw [satScalar_eq_div ht₀]
      exact div_le_self ht₀ (by linarith)
    _ = a := cfc_id ℝ a (IsSelfAdjoint.of_nonneg ha)

theorem half_smul_le_saturate {a : A} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 / 2 : ℝ) • a ≤ saturate a := by
  rw [saturate_eq_cfc ha, ← cfc_const_mul_id (1 / 2 : ℝ) a (IsSelfAdjoint.of_nonneg ha)]
  refine cfc_mono (fun t ht => ?_) (by fun_prop)
    ((satScalar_continuousOn ha).mono (spectrum_subset_quasispectrum ℝ a))
  have ht₀ := spectrum_nonneg_of_nonneg ha ht
  have ht₁ := (CFC.le_one_iff (R := ℝ) a (IsSelfAdjoint.of_nonneg ha)).mp ha1 t ht
  rw [satScalar_eq_div ht₀, le_div_iff₀ (show 0 < 1 + t by linarith)]
  nlinarith [mul_nonneg ht₀ (show 0 ≤ 1 - t by linarith)]

/-- A saturation of an element dominated by a positive scalar multiple
of a support projection is an effect under that very projection. -/
theorem saturate_le_projection_of_le_smul {a e : A} (ha : 0 ≤ a) (he : IsStarProjection e)
    {r : ℝ} (hr : 0 < r) (hle : a ≤ r • e) : saturate a ≤ e := by
  let b := r⁻¹ • saturate a
  have hb0 : 0 ≤ b := smul_nonneg (inv_nonneg.mpr hr.le) (saturate_nonneg ha)
  have hb1 : b ≤ e := by
    calc
      b ≤ r⁻¹ • (r • e) :=
        smul_le_smul_of_nonneg_left ((saturate_le_self ha).trans hle) (inv_nonneg.mpr hr.le)
      _ = e := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hconj : e * saturate a * e = saturate a := by
    have hc := congrArg (fun z : A => r • z) (he.conjugate_of_nonneg_of_le hb0 hb1)
    simpa only [b, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using hc
  calc
    saturate a = e * saturate a * e := hconj.symm
    _ ≤ e * 1 * e := by
      simpa only [he.isSelfAdjoint.star_eq] using star_right_conjugate_le_conjugate (saturate_le_one ha) e
    _ = e := by rw [mul_one, he.isIdempotentElem.eq]

end Saturation

open ConcreteVectorState DecreasingEffects

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Each genuinely directed monotone net of concrete effects has its Loewner
LUB in the same algebra. A WOT cluster point provides it. -/
theorem exists_isLUB_of_monotone_effects {ι : Type*} [Preorder ι]
    [(atTop : Filter ι).NeBot] (M : VonNeumannAlgebra H)
    (a : ι → M.toStarSubalgebra) (ham : Monotone a)
    (ha : ∀ i, a i ∈ Icc 0 1) :
    ∃ s : M.toStarSubalgebra, s ∈ Icc 0 1 ∧ IsLUB (range a) s ∧
      Tendsto (fun i => normToWOT M (a i)) atTop (𝓝 (normToWOT M s)) := by
  let X (i : ι) := ContinuousLinearMapWOT.ofCLM (a i).val
  let E := {T : H →WOT[ℂ] H | T.toCLM ∈ M ∧ 0 ≤ T.toCLM ∧ T.toCLM ≤ 1}
  have hE : IsCompact E := ExpectationGapWOT.isCompact_vonNeumann_Icc_zero M 1
  have hX (i : ι) : X i ∈ E := ⟨(a i).property, (ha i).1, (ha i).2⟩
  have hmap : map X (atTop : Filter ι) ≤ 𝓟 E :=
    le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hX))
  obtain ⟨T, hT, hcl⟩ := hE.exists_mapClusterPt hmap
  let s : M.toStarSubalgebra := ⟨T.toCLM, hT.1⟩
  have hLUB {U : H →WOT[ℂ] H} (hU : U ∈ E) (hc : MapClusterPt U atTop X) :
      IsLUB (range a) (⟨U.toCLM, hU.1⟩ : M.toStarSubalgebra) := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (isClosed_operator_ge (a i).val).mem_of_mapClusterPt hc
        ((eventually_ge_atTop i).mono (fun j hij => ham hij))
    · intro b hb
      exact (isClosed_operator_le b.val).mem_of_mapClusterPt hc
        (Eventually.of_forall fun i => hb (mem_range_self i))
  have hs := hLUB hT hcl
  refine ⟨s, ⟨hT.2.1, hT.2.2⟩, hs, tendsto_subtype_rng.mpr ?_⟩
  apply hE.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hX)
  intro U hU hc
  apply ContinuousLinearMapWOT.toCLM_injective
  exact congrArg Subtype.val ((hLUB hU hc).unique hs)

section Criterion

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- In a represented corner with a faithful WOT-continuous positive mass,
sequential order decay of a monotone real linear functional implies its
uniform absolute continuity on corner effects. No global faithfulness or
order-normality-to-continuity criterion is presumed. -/
theorem exists_mass_threshold_of_orderDecay (M : VonNeumannAlgebra H)
    (e : M.toStarSubalgebra) (he : IsStarProjection e)
    (ω f : M.toStarSubalgebra →ₗ[ℝ] ℝ)
    (hω : Monotone ω) (hf : Monotone f)
    (hωcont : Continuous (fun T : WOTCarrier M => ω (wotToNorm M T)))
    (hfaithful : ∀ x ∈ Icc 0 e, ω x = 0 → x = 0)
    (hdecay : ∀ a : ℕ → M.toStarSubalgebra, Antitone a → (∀ n, a n ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun n => f (a n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc 0 e, ω x < δ → f x < ε := by
  classical
  by_contra! hneg
  let r : ℝ := 1 / 2
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  choose x hxe hmass hval using fun n : ℕ => hneg (r ^ n) (pow_pos hr0 n)
  have he1 : e ≤ 1 := sub_nonneg.mp he.one_sub.nonneg
  let X (n : ℕ) (F : Finset ℕ) := ∑ k ∈ F, x (n + k)
  have hX0 (n : ℕ) (F : Finset ℕ) : 0 ≤ X n F :=
    Finset.sum_nonneg fun k _ => (hxe (n + k)).1
  let u (n : ℕ) (F : Finset ℕ) := saturate (X n F)
  have hu0 (n : ℕ) (F : Finset ℕ) : 0 ≤ u n F := saturate_nonneg (hX0 n F)
  have hue (n : ℕ) (F : Finset ℕ) : u n F ≤ e := by
    by_cases hc : F.card = 0
    · have hF := Finset.card_eq_zero.mp hc
      simp [u, X, hF, he.nonneg]
    · have hXle : X n F ≤ F.card • e := by
        simpa only [X, Finset.sum_const] using
          (Finset.sum_le_sum (s := F) (fun k _ => (hxe (n + k)).2))
      have hcp : (0 : ℝ) < (F.card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hc
      exact saturate_le_projection_of_le_smul (hX0 n F) he hcp (by
        simpa only [Nat.cast_smul_eq_nsmul] using hXle)
  have huM (n : ℕ) : Monotone (u n) := by
    intro F G hFG
    apply saturate_monotoneOn (A := M.toStarSubalgebra) (hX0 n F) (hX0 n G)
    exact Finset.sum_le_sum_of_subset_of_nonneg hFG (fun k _ _ => (hxe (n + k)).1)
  have hunit (n : ℕ) (F : Finset ℕ) : u n F ∈ Icc 0 1 :=
    ⟨hu0 n F, (hue n F).trans he1⟩
  choose s hs hsSup hsLim using fun n : ℕ =>
    exists_isLUB_of_monotone_effects M (u n) (huM n) (hunit n)
  have hse (n : ℕ) : s n ≤ e := (hsSup n).2 (by
    rintro _ ⟨F, rfl⟩
    exact hue n F)
  have hsanti : Antitone s := antitone_nat_of_succ_le fun n => (hsSup (n + 1)).2 (by
    rintro _ ⟨F, rfl⟩
    let j : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
    have hshift : u (n + 1) F = u n (F.map j) := by
      change saturate (∑ k ∈ F, x ((n + 1) + k)) =
        saturate (∑ k ∈ F.map j, x (n + k))
      rw [Finset.sum_map]
      simp only [j, Function.Embedding.coeFn_mk, Nat.succ_add, Nat.add_succ]
    rw [hshift]
    exact (hsSup n).1 (mem_range_self (F.map j)))
  let C (n : ℕ) := r ^ n * (1 - r)⁻¹
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0.le hr1
  have hC0 : Tendsto C atTop (𝓝 0) := by
    simpa only [C, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const ((1 - r)⁻¹)
  have hωu (n : ℕ) (F : Finset ℕ) : ω (u n F) ≤ C n := by
    calc
      _ ≤ ω (X n F) := hω (saturate_le_self (hX0 n F))
      _ = ∑ k ∈ F, ω (x (n + k)) := map_sum ω _ _
      _ ≤ ∑ k ∈ F, r ^ n * r ^ k := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [← pow_add]
        exact (hmass (n + k)).le
      _ ≤ ∑' k : ℕ, r ^ n * r ^ k :=
        (hgeom.mul_left (r ^ n)).sum_le_tsum F (fun k _ => by positivity)
      _ = C n := by
        rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  have hωs (n : ℕ) : ω (s n) ≤ C n := by
    have hlim : Tendsto (fun F => ω (u n F)) atTop (𝓝 (ω (s n))) :=
      (hωcont.tendsto (normToWOT M (s n))).comp (hsLim n)
    exact le_of_tendsto hlim (Eventually.of_forall (hωu n))
  have hfs (n : ℕ) : ε / 2 ≤ f (s n) := by
    have hxle : (1 / 2 : ℝ) • x n ≤ u n {0} := by
      simpa [u, X] using half_smul_le_saturate (hxe n).1 ((hxe n).2.trans he1)
    have hh := hf (hxle.trans ((hsSup n).1 (mem_range_self ({0} : Finset ℕ))))
    rw [map_smul, smul_eq_mul] at hh
    linarith [hval n]
  obtain ⟨t, ht, htSup, -⟩ := exists_isLUB_of_monotone_effects M
    (fun n => 1 - s n)
    (fun _ _ hnm => sub_le_sub_left (hsanti hnm) 1)
    (fun n => ⟨sub_nonneg.mpr (hs n).2, sub_le_self _ (hs n).1⟩)
  let a := 1 - t
  have haInf : IsGLB (range s) a := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact sub_le_comm.mp (htSup.1 (mem_range_self n))
    · intro b hb
      apply le_sub_comm.mp
      apply htSup.2
      rintro _ ⟨n, rfl⟩
      exact sub_le_sub_left (hb (mem_range_self n)) 1
  have ha0 : 0 ≤ a := sub_nonneg.mpr ht.2
  have hae : a ≤ e := (haInf.1 (mem_range_self 0)).trans (hse 0)
  have hωa : ω a ≤ 0 := ge_of_tendsto hC0 (Eventually.of_forall fun n =>
    (hω (haInf.1 (mem_range_self n))).trans (hωs n))
  have haZ : a = 0 := hfaithful a ⟨ha0, hae⟩
    (le_antisymm hωa (by simpa only [map_zero] using hω ha0))
  have hz : IsGLB (range s) 0 := haZ ▸ haInf
  have hlim := hdecay s hsanti (fun n => (hs n).2) hz
  exact (not_le_of_gt (half_pos hε)) (ge_of_tendsto hlim (Eventually.of_forall hfs))

end Criterion

end ExpectationGap.PositiveFaithfulTail
