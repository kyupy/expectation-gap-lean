import CentralSupportSOT
import CentralCarrierAssembly
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Gluing expectations on central summands

The index set of central projections is arbitrary. Compatibility
in the directed net of finite sums is an algebraic consequence of
central orthogonality, and the strong exhaustion of the unit follows
from the actual closed-sum projection. This module does not assume
a type decomposition or that a finite algebra admits a trace.
-/

open scoped BigOperators Classical Topology ComplexOrder
open Filter ContinuousLinearMap Set

namespace ExpectationGap.CentralProjectionAssembly

open ConcreteVectorState UltraweakOperations Statement CentralSupport
open Candidate2CentralCarrierGluing Candidate2CentralCarrierAssembly

noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

section UniformBound

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- Elementary uniform bound for positive subunital maps. No sharp
contractivity result is needed to assemble a directed net. -/
theorem opNorm_le_four_of_pos_subunital (L : A →L[ℂ] B)
    (hL : ∀ X, 0 ≤ X → 0 ≤ L X) (h₁ : L 1 ≤ 1) : ‖L‖ ≤ 4 := by
  have hm : Monotone L := by
    intro x y h
    exact sub_nonneg.mp (by rw [← map_sub]; exact hL _ (sub_nonneg.mpr h))
  have hnorm (x : A) (hx : 0 ≤ x) : ‖L x‖ ≤ ‖x‖ := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap (L x) (norm_nonneg x) (hL x hx)).2
    calc
      L x ≤ L (algebraMap ℝ A ‖x‖) :=
        hm (IsSelfAdjoint.le_algebraMap_norm_self x (IsSelfAdjoint.of_nonneg hx))
      _ = (‖x‖ : ℂ) • L 1 := by
        rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul]
      _ ≤ (‖x‖ : ℂ) • (1 : B) :=
        smul_le_smul_of_nonneg_left h₁ (Complex.zero_le_real.mpr (norm_nonneg _))
      _ = algebraMap ℝ B ‖x‖ := by rw [Complex.coe_smul, Algebra.algebraMap_eq_smul_one]
  apply L.opNorm_le_bound (by norm_num)
  intro x
  obtain ⟨y, hy, hbound, hsum⟩ := CStarAlgebra.exists_sum_four_nonneg x
  calc
    ‖L x‖ = ‖∑ i : Fin 4, Complex.I ^ (i : ℕ) • L (y i)‖ := by
      conv_lhs => rw [hsum]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 4, ‖Complex.I ^ (i : ℕ) • L (y i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
        using (hnorm (y i) (hy i)).trans (hbound i)
    _ = 4 * ‖x‖ := by simp

end UniformBound

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
  (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)

local notation "A" => M.toStarSubalgebra
local notation "B" => P.toStarSubalgebra
local notation "Op" => K →L[ℂ] K

/-- The ambient lift of an expectation on one central projection:
it is supported on the projection and fixes that part of the range.
The centrality and projection properties themselves are kept separate. -/
structure SupportedExpectation (e : B) where
  map : A →L[ℂ] B
  normal : Normal M P map
  positive : ∀ X, 0 ≤ X → 0 ≤ map X
  support : ∀ X, e * map X = map X
  fix : ∀ a, map (j a) = e * a
  left : ∀ a X, map (j a * X) = a * map X
  right : ∀ a X, map (X * j a) = map X * a

private theorem normal_sum {ι : Type*} (T : ι → A →L[ℂ] B)
    (hT : ∀ i, Normal M P (T i)) (F : Finset ι) :
    Normal M P (fun X => ∑ i ∈ F, T i X) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact @continuous_const _ _ (ultraweakTopology M) (ultraweakTopology P) _
  | @insert i F hi hF =>
    simp only [Finset.sum_insert hi]
    let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
    exact continuous_ultraweak_add_of P (hT i) hF

/-- Glue the supported maps when the closed sum of an arbitrary
orthogonal family of central projections is the whole carrier. -/
theorem glue_central_expectations (hj : Normal P M j) (C : Set Op)
    (e : C → B) (heval : ∀ i, (e i).val = i.val)
    (he : ∀ i, IsStarProjection (e i)) (hc : ∀ (i : C) (a : B), e i * a = a * e i)
    (ho : C.Pairwise fun a b => a * b = 0) (hcover : coverProjection C = 1)
    (T : ∀ i, SupportedExpectation M P j (e i)) :
    ∃ E : A →L[ℂ] B, IsExpectation j E ∧ Normal M P E := by
  classical
  let q (F : Finset C) : B := ∑ i ∈ F, e i
  let L (F : Finset C) : A →L[ℂ] B := ∑ i ∈ F, (T i).map
  have heo (i k : C) (hik : i ≠ k) : e i * e k = 0 := by
    apply Subtype.ext
    change (e i).val * (e k).val = 0
    rw [heval, heval]
    exact ho i.property k.property (fun h => hik (Subtype.ext h))
  have hq (F : Finset C) : IsStarProjection (q F) := by
    apply IsStarProjection.sum (fun i _ => he i)
    exact fun i _ k _ hne => ((he i).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
      (he k).isSelfAdjoint).mpr (heo i k hne)
  have hL (F : Finset C) (X : A) : L F X = ∑ i ∈ F, (T i).map X :=
    sum_apply _ _ _
  have hstrong (x : K) : Tendsto (fun F => (q F).val x) atTop (𝓝 x) := by
    have hproj (a : Op) (ha : a ∈ C) : IsStarProjection a := by
      have h : (e ⟨a, ha⟩).val = a := heval ⟨a, ha⟩
      rw [← h]
      exact (he ⟨a, ha⟩).map P.toStarSubalgebra.subtype
    have hgram (a : Op) (ha : a ∈ C) : star a * a = a := by
      rw [(hproj a ha).isSelfAdjoint.star_eq, (hproj a ha).isIdempotentElem.eq]
    have h := finiteSupport_tendsto_apply (C := C)
      (fun a ha => by rw [mul_assoc, hgram a ha, (hproj a ha).isIdempotentElem.eq])
      (fun a ha b hb hn => by
        change (star a * a) * (star b * b) = 0
        rw [hgram a ha, hgram b hb, ho ha hb hn]) x
    have heval' (F : Finset C) : (q F).val = finiteSupport C F := by
      change P.toStarSubalgebra.subtype (∑ i ∈ F, e i) = ∑ i ∈ F, star i.val * i.val
      simp only [map_sum, hgram _ (Subtype.property _)]
      apply Finset.sum_congr rfl
      intro i _
      exact heval i
    simpa only [heval', hcover, one_apply_eq_self] using h
  have hnorm (F : Finset C) : ‖L F‖ ≤ 4 := by
    apply opNorm_le_four_of_pos_subunital
    · intro X hX
      rw [hL]
      exact Finset.sum_nonneg (fun i _ => (T i).positive X hX)
    · have h : L F 1 = q F := by
        simp only [hL, ← map_one j, (T _).fix, mul_one, q]
      rw [h]
      exact sub_nonneg.mp (hq F).one_sub_nonneg
  have hcq (F : Finset C) (a : B) : q F * a = a * q F := by
    simp only [q, Finset.sum_mul, Finset.mul_sum, hc]
  have ht (F : Finset C) (i : C) (X : A) :
      q F * (T i).map X = if i ∈ F then (T i).map X else 0 := by
    have term (k : C) (hki : k ≠ i) : e k * (T i).map X = 0 := by
      nth_rw 1 [← (T i).support X]
      rw [← mul_assoc, heo k i hki, zero_mul]
    simp only [q, Finset.sum_mul]
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi (fun k _ hk => term k hk), (T i).support]
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      exact fun k hk => term k (fun heq => hi (heq ▸ hk))
  have hactive (F : Finset C) (X : A) : q F * L F X = L F X := by
    rw [hL, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => (ht F i X).trans (ite_eq_left hi))
  have hcomp (F G : Finset C) (hFG : F ≤ G) (X : A) :
      cut P (q F) (L G X) = L F X := by
    have heq : q F * L G X = L F X := by
      rw [hL G X, Finset.mul_sum]
      rw [← Finset.sum_subset hFG (fun i _ hi => (ht F i X).trans (ite_eq_right hi))]
      rw [← Finset.mul_sum, ← hL F X]
      exact hactive F X
    rw [cut, heq, ← hcq, hactive]
  have hfix (F : Finset C) (a : B) : L F (j a) = cut P (q F) a := by
    have h : L F (j a) = q F * a := by simp only [hL, (T _).fix, q, Finset.sum_mul]
    rw [h, cut, ← hcq, ← mul_assoc, (hq F).isIdempotentElem.eq]
  obtain ⟨E, hE, hn, _⟩ := exists_normal_expectation_of_finite_cuts M P j hj q
    (fun F => (hq F).isSelfAdjoint) (fun F => (hq F).norm_le) hstrong L 4 (by norm_num)
    hnorm (fun F => by
      have h : (L F : A → B) = fun X => ∑ i ∈ F, (T i).map X := funext (hL F)
      rw [h]
      exact normal_sum M P (fun i => (T i).map) (fun i => (T i).normal) F)
    (fun F X hX => by rw [hL]; exact Finset.sum_nonneg (fun i _ => (T i).positive X hX))
    hcomp hfix
    (fun F G _ a X => by simp only [hL, (T _).left, Finset.mul_sum])
    (fun F G _ a X => by simp only [hL, (T _).right, Finset.sum_mul])
  exact ⟨E, hE, hn⟩

/-- To get a global normal expectation it suffices to find a nonzero
centrally supported expected piece inside each nonzero central projection.
The maximal family is allowed to have arbitrary cardinality. -/
theorem exists_normal_expectation_of_local (hj : Normal P M j)
    (hlocal : ∀ z : B, IsStarProjection z → z ≠ 0 → z.val ∈ P.commutant →
      ∃ e : B, z * e = e ∧ e ≠ 0 ∧ IsStarProjection e ∧ e.val ∈ P.commutant ∧
        Nonempty (SupportedExpectation M P j e)) :
    ∃ E : A →L[ℂ] B, IsExpectation j E ∧ Normal M P E := by
  classical
  let allowed : Set Op := {x | ∃ e : B, e.val = x ∧ e ≠ 0 ∧ IsStarProjection e ∧
    e.val ∈ P.commutant ∧ Nonempty (SupportedExpectation M P j e)}
  obtain ⟨C, hC, horth, hmax⟩ := exists_maximal_pairwise allowed (fun a b => a * b = 0)
  let e (i : C) : B := Classical.choose (hC i.property)
  have hdata (i : C) := Classical.choose_spec (hC i.property)
  have heval (i : C) : (e i).val = i.val := (hdata i).1
  have he (i : C) : IsStarProjection (e i) := (hdata i).2.2.1
  have hec (i : C) : (e i).val ∈ P.commutant := (hdata i).2.2.2.1
  have hc (i : C) (a : B) : e i * a = a * e i :=
    Subtype.ext ((VonNeumannAlgebra.mem_commutant_iff.mp (hec i) a.val a.property).symm)
  let z := coverProjection C
  have hCm : C ⊆ P := by
    intro a ha
    have h : (e ⟨a, ha⟩).val = a := heval ⟨a, ha⟩
    rw [← h]
    exact (e ⟨a, ha⟩).property
  have hCc : C ⊆ P.commutant := by
    intro a ha
    have h : (e ⟨a, ha⟩).val = a := heval ⟨a, ha⟩
    rw [← h]
    exact hec ⟨a, ha⟩
  have hzp : IsStarProjection z := coverProjection_projection C
  have hs (a : Op) (ha : a ∈ C) : z * a = a := by
    have hp : IsStarProjection a := by
      have h : (e ⟨a, ha⟩).val = a := heval ⟨a, ha⟩
      rw [← h]
      exact (he ⟨a, ha⟩).map P.toStarSubalgebra.subtype
    simpa only [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] using
      (coverProjection_mul_initial (C := C) ha)
  have hcover : z = 1 := by
    by_contra hn
    let r : B := ⟨1 - z, sub_mem (one_mem _) (coverProjection_mem P hCm)⟩
    have hr : IsStarProjection r := by
      rw [isStarProjection_iff']
      exact ⟨Subtype.ext hzp.one_sub.isIdempotentElem.eq,
        Subtype.ext hzp.one_sub.isSelfAdjoint.star_eq⟩
    have hr0 : r ≠ 0 := fun h => hn (sub_eq_zero.mp (congrArg Subtype.val h)).symm
    have hrc : r.val ∈ P.commutant :=
      sub_mem (one_mem _) (coverProjection_mem P.commutant hCc)
    obtain ⟨d, hrd, hd0, hdp, hdc, hd⟩ := hlocal r hr hr0 hrc
    have hrd' : d * r = d := by
      simpa only [star_mul, hr.isSelfAdjoint.star_eq, hdp.isSelfAdjoint.star_eq] using congrArg star hrd
    have hkill (a : Op) (ha : a ∈ C) : d.val * a = 0 := by
      have hra : r.val * a = 0 := by
        change (1 - z) * a = 0
        rw [sub_mul, one_mul, hs a ha, sub_self]
      calc
        d.val * a = (d.val * r.val) * a := by rw [show d.val * r.val = d.val from congrArg Subtype.val hrd']
        _ = 0 := by rw [mul_assoc, hra, mul_zero]
    have hD : d.val ∈ C := hmax _ ⟨d, rfl, hd0, hdp, hdc, hd⟩ (fun a ha _ =>
      ⟨hkill a ha, (VonNeumannAlgebra.mem_commutant_iff.mp hdc a (hCm ha)).trans (hkill a ha)⟩)
    have hd' : d * d = 0 := Subtype.ext (hkill d.val hD)
    exact hd0 (hdp.isIdempotentElem.eq.symm.trans hd')
  exact glue_central_expectations M P j hj C e heval he hc horth hcover
    (fun i => Classical.choice ((hdata i).2.2.2.2))

end
end ExpectationGap.CentralProjectionAssembly
