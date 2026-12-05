import SignedRefinementStability
import FixedStateEnsembleTransfer

/-!
# A fixed coarse partition for scalar Jordan refinement

The cells carry actual positive scalar functionals on a unital C*-algebra.
A refinement is a parent map together with the pointwise signed identities.
Support effects for the individual Jordan splittings are explicit inputs.
No realization of a predual or standard form is used in choosing the
single coarse partition, so the result applies to normal Jordan pieces
whenever these are supplied.
-/

noncomputable section
open scoped BigOperators ComplexOrder

namespace Candidate2FiniteCoarse

open Candidate2SignedRefinement

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A scalar signed split cut by an effect supporting its negative part. -/
structure Split (A : Type*) [CStarAlgebra A] [PartialOrder A] where
  plus : A →ₚ[ℂ] ℂ
  minus : A →ₚ[ℂ] ℂ
  cut : A
  cut_nonneg : 0 ≤ cut
  cut_le_one : cut ≤ 1
  plus_cut_zero : plus cut = 0
  minus_compl_zero : minus (1 - cut) = 0

/-- The genuine bounded signed functional carried by a cell. -/
def Split.signed (s : Split A) : A →L[ℂ] ℂ := bounded s.plus - bounded s.minus

@[simp] theorem Split.signed_apply (s : Split A) (x : A) : s.signed x = s.plus x - s.minus x := rfl

private theorem test_effect_le_norm (f : A →L[ℂ] ℂ) {q : A}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ‖f q‖ ≤ ‖f‖ :=
  (f.le_opNorm q).trans <| mul_le_of_le_one_right (norm_nonneg _) <|
    (CStarAlgebra.norm_le_one_iff_of_nonneg q hq0).mpr hq1

/-- The negative mass is bounded by the norm of the original signed map. -/
theorem Split.minus_mass_le_norm (s : Split A) : mass s.minus ≤ ‖s.signed‖ := by
  have he : s.minus 1 = s.minus s.cut := sub_eq_zero.mp <| by
    simpa only [map_sub] using s.minus_compl_zero
  calc
    _ ≤ ‖s.minus 1‖ := Complex.re_le_norm _
    _ = ‖s.signed s.cut‖ := by rw [s.signed_apply, s.plus_cut_zero, zero_sub, norm_neg, ← he]
    _ ≤ _ := test_effect_le_norm _ s.cut_nonneg s.cut_le_one

/-- The positive mass is bounded by the norm of the original signed map. -/
theorem Split.plus_mass_le_norm (s : Split A) : mass s.plus ≤ ‖s.signed‖ := by
  have he : s.plus (1 - s.cut) = s.plus 1 := by rw [map_sub, s.plus_cut_zero, sub_zero]
  calc
    _ ≤ ‖s.plus 1‖ := Complex.re_le_norm _
    _ = ‖s.signed (1 - s.cut)‖ := by rw [s.signed_apply, s.minus_compl_zero, sub_zero, he]
    _ ≤ _ := test_effect_le_norm _ (sub_nonneg.mpr s.cut_le_one) (sub_le_self _ s.cut_nonneg)

/-- A partition of the signed functional into finitely many indexed cells. -/
structure Partition (A : Type*) [CStarAlgebra A] [PartialOrder A] where
  size : ℕ
  piece : Fin size → Split A

/-- The sum of the positive pieces, which will be fixed after choosing a coarse partition. -/
def Partition.positive (Q : Partition A) : A →ₚ[ℂ] ℂ := ∑ i, (Q.piece i).plus

/-- The total negative mass is the scalar optimized over all partitions. -/
def Partition.negativeMass (Q : Partition A) : ℝ := ∑ i, mass (Q.piece i).minus

/-- The sum of the norms of the original signed cells. -/
def Partition.signedBudget (Q : Partition A) : ℝ := ∑ i, ‖(Q.piece i).signed‖

omit [StarOrderedRing A] in
private theorem mass_sum {I : Type*} (s : Finset I) (p : I → A →ₚ[ℂ] ℂ) :
    mass (∑ i ∈ s, p i) = ∑ i ∈ s, mass (p i) := by
  simp only [mass, sum_apply]
  exact map_sum Complex.reAddGroupHom (fun i ↦ p i 1) s

private theorem bounded_sum {I : Type*} (s : Finset I) (p : I → A →ₚ[ℂ] ℂ) :
    bounded (∑ i ∈ s, p i) = ∑ i ∈ s, bounded (p i) := by
  ext x
  simp only [bounded_apply, sum_apply]

/-- Uniform signed norm control supplies the negative mass bound. -/
theorem Partition.negativeMass_le_budget (Q : Partition A) : Q.negativeMass ≤ Q.signedBudget :=
  Finset.sum_le_sum fun i _ ↦ (Q.piece i).minus_mass_le_norm

/-- The same signed norm control bounds the mass of the aggregate positive part. -/
theorem Partition.positiveMass_le_budget (Q : Partition A) : mass Q.positive ≤ Q.signedBudget := by
  rw [Partition.positive, mass_sum]
  exact Finset.sum_le_sum fun i _ ↦ (Q.piece i).plus_mass_le_norm

/-- Group fine cells by their parent; their signed sums must match the old cells. -/
structure Refines (coarse fine : Partition A) where
  parent : Fin fine.size → Fin coarse.size
  signed_fiber : ∀ i x, (coarse.piece i).signed x =
    ∑ j ∈ Finset.univ with parent j = i, (fine.piece j).signed x

/-- The positive part of a grouped fine cell. -/
def Refines.groupPlus {C Q : Partition A} (R : Refines C Q) (i : Fin C.size) : A →ₚ[ℂ] ℂ :=
  ∑ j ∈ Finset.univ with R.parent j = i, (Q.piece j).plus

/-- The negative part of a grouped fine cell. -/
def Refines.groupMinus {C Q : Partition A} (R : Refines C Q) (i : Fin C.size) : A →ₚ[ℂ] ℂ :=
  ∑ j ∈ Finset.univ with R.parent j = i, (Q.piece j).minus

theorem Refines.group_split {C Q : Partition A} (R : Refines C Q) (i : Fin C.size) (x : A) :
    (C.piece i).plus x - (C.piece i).minus x = R.groupPlus i x - R.groupMinus i x := by
  simpa only [Split.signed_apply, groupPlus, groupMinus, sum_apply, Finset.sum_sub_distrib]
    using R.signed_fiber i x

theorem Refines.sum_groupPlus {C Q : Partition A} (R : Refines C Q) :
    ∑ i, R.groupPlus i = Q.positive := Finset.sum_fiberwise Finset.univ R.parent (fun j ↦ (Q.piece j).plus)

theorem Refines.sum_groupMinus_mass {C Q : Partition A} (R : Refines C Q) :
    ∑ i, mass (R.groupMinus i) = Q.negativeMass := by
  simp only [groupMinus, mass_sum]
  exact Finset.sum_fiberwise Finset.univ R.parent (fun j ↦ mass (Q.piece j).minus)

theorem Refines.total_gap {C Q : Partition A} (R : Refines C Q) :
    ∑ i, gap (C.piece i).minus (R.groupMinus i) = Q.negativeMass - C.negativeMass := by
  simp only [gap, Finset.sum_sub_distrib, R.sum_groupMinus_mass, Partition.negativeMass]

/-- Negative mass is monotone under refinement, even though the grouped
fine positive and negative maps need not themselves be a Jordan split. -/
theorem Refines.negativeMass_mono {C Q : Partition A} (R : Refines C Q) :
    C.negativeMass ≤ Q.negativeMass := by
  apply sub_nonneg.mp
  rw [← R.total_gap]
  exact Finset.sum_nonneg fun i _ ↦ (local_refinement_error _ _ _ _ (R.group_split i)
    _ (C.piece i).cut_nonneg (C.piece i).cut_le_one (C.piece i).plus_cut_zero
    (C.piece i).minus_compl_zero).1

/-- The actual norm estimate for a grouped refinement. -/
theorem Refines.uniform_norm_bound {C Q : Partition A} (R : Refines C Q) {d M : ℝ}
    (hd : Q.negativeMass - C.negativeMass ≤ d) (hM : Q.negativeMass ≤ M) :
    ‖bounded Q.positive - bounded C.positive‖ ≤ d + 2 * Real.sqrt (d * M) := by
  have h := near_maximal_refinement_error Finset.univ (fun i ↦ (C.piece i).plus)
    (fun i ↦ (C.piece i).minus) R.groupPlus R.groupMinus (fun i ↦ (C.piece i).cut)
    R.group_split (fun i ↦ (C.piece i).cut_nonneg) (fun i ↦ (C.piece i).cut_le_one)
    (fun i ↦ (C.piece i).plus_cut_zero) (fun i ↦ (C.piece i).minus_compl_zero)
    (show (∑ i, gap (C.piece i).minus (R.groupMinus i)) ≤ d from R.total_gap ▸ hd)
    (show (∑ i, mass (R.groupMinus i)) ≤ M from R.sum_groupMinus_mass ▸ hM)
  rw [← bounded_sum, R.sum_groupPlus, ← bounded_sum] at h
  exact h

private theorem choose_small_modulus (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d + 2 * Real.sqrt (d * M) ≤ ε := by
  have hc : Continuous (fun t : ℝ ↦ t + 2 * Real.sqrt (t * M)) :=
    continuous_id.add (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_id.mul continuous_const)))
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : ℝ))) ε hε
  have hd : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hh := h hd
  simp only [Real.dist_eq, zero_mul, Real.sqrt_zero, mul_zero, add_zero, sub_zero] at hh
  exact ⟨δ / 2, half_pos hδ, (le_abs_self _).trans hh.le⟩

omit [StarOrderedRing A] in
/-- The coarse partition may be fixed once and for all: any refinement has
negative excess at most the prescribed distance from the supremum. -/
theorem choose_coarse_negative_budget {I : Type*} [Nonempty I] (Q : I → Partition A)
    {M d : ℝ} (hM : ∀ i, (Q i).negativeMass ≤ M) (hd : 0 < d) :
    ∃ coarse : I, ∀ fine : I, (Q fine).negativeMass - (Q coarse).negativeMass ≤ d := by
  let masses := Set.range (fun i ↦ (Q i).negativeMass)
  have hb : BddAbove masses := ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩
  have hne : masses.Nonempty := Set.range_nonempty _
  obtain ⟨_, ⟨coarse, rfl⟩, hcoarse⟩ := exists_lt_of_lt_csSup hne
    (show sSup masses - d < sSup masses from sub_lt_self _ hd)
  refine ⟨coarse, fun fine ↦ ?_⟩
  have hf : (Q fine).negativeMass ≤ sSup masses := le_csSup hb ⟨fine, rfl⟩
  linarith

/-- A single coarse positive functional controls every fine positive sum
in norm, with the same mass bound used for the fixed-state comparison. -/
theorem choose_coarse_partition {I : Type*} [Nonempty I] (Q : I → Partition A)
    {M ε : ℝ} (hM : ∀ i, (Q i).signedBudget ≤ M) (hε : 0 < ε) :
    ∃ coarse : I, mass (Q coarse).positive ≤ M ∧
      ∀ fine : I, Refines (Q coarse) (Q fine) →
        ‖bounded (Q fine).positive - bounded (Q coarse).positive‖ ≤ ε := by
  have hneg (i : I) : (Q i).negativeMass ≤ M := (Q i).negativeMass_le_budget.trans (hM i)
  obtain ⟨d, hd, hmod⟩ := choose_small_modulus M hε
  obtain ⟨coarse, hcoarse⟩ := choose_coarse_negative_budget Q hneg hd
  exact ⟨coarse, (Q coarse).positiveMass_le_budget.trans (hM coarse),
    fun fine R ↦ (R.uniform_norm_bound (hcoarse fine) (hneg fine)).trans hmod⟩

/-- Testing a positive functional after a two-sided compression. -/
def compressed (f : A →ₚ[ℂ] ℂ) (q : A) : A →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x ↦ f (star q * x * q)
      map_add' := by intro x y; simp only [mul_add, add_mul, map_add]
      map_smul' := by intro t x; simp only [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply] }
  monotone' := fun _ _ h ↦ f.monotone' (star_left_conjugate_le_conjugate h q)

@[simp]
theorem compressed_apply (f : A →ₚ[ℂ] ℂ) (q x : A) :
    compressed f q x = f (star q * x * q) := rfl

/-- Nonnegative scalar multiples stay in the cone of positive maps. -/
def scaled (f : A →ₚ[ℂ] ℂ) (t : ℝ) (ht : 0 ≤ t) : A →ₚ[ℂ] ℂ where
  toLinearMap := (t : ℂ) • f.toLinearMap
  monotone' := by
    intro x y h
    exact mul_le_mul_of_nonneg_left (f.monotone' h) (Complex.le_def.mpr ⟨ht, rfl⟩)

omit [StarOrderedRing A] in
@[simp]
theorem scaled_apply (f : A →ₚ[ℂ] ℂ) (t : ℝ) (ht : 0 ≤ t) (x : A) :
    scaled f t ht x = (t : ℂ) * f x := rfl

omit [StarOrderedRing A] in
private theorem mass_add (p q : A →ₚ[ℂ] ℂ) : mass (p + q) = mass p + mass q :=
  Complex.add_re _ _

omit [StarOrderedRing A] in
private theorem mass_scaled (p : A →ₚ[ℂ] ℂ) (t : ℝ) (ht : 0 ≤ t) :
    mass (scaled p t ht) = t * mass p := by
  simp only [mass, scaled_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem mass_compressed_le (f : A →ₚ[ℂ] ℂ) (q : A) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    mass (compressed f q) ≤ (f q).re := by
  have hqq : q * q ≤ q := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hq0
    ((CStarAlgebra.norm_le_one_iff_of_nonneg q hq0).mpr hq1)
  rw [mass, compressed_apply, (IsSelfAdjoint.of_nonneg hq0).star_eq, mul_one]
  exact (Complex.le_def.mp (f.monotone' hqq)).1

omit [StarOrderedRing A] in
private theorem value_nonneg (f : A →ₚ[ℂ] ℂ) {x : A} (hx : 0 ≤ x) : 0 ≤ (f x).re :=
  (Complex.le_def.mp (f.map_nonneg hx)).1

omit [StarOrderedRing A] in
private theorem value_le_of_re_le {f g : A →ₚ[ℂ] ℂ} {x : A} (hx : 0 ≤ x)
    (h : (f x).re ≤ (g x).re) : f x ≤ g x := by
  exact Complex.le_def.mpr ⟨h, (Complex.le_def.mp (f.map_nonneg hx)).2.symm.trans
    (Complex.le_def.mp (g.map_nonneg hx)).2⟩

/-- The operator weighted Young bound uses positivity of the conjugate by
the linear combination `t • q - (1 - q)`. -/
private theorem weighted_corner_bound (b : A →ₚ[ℂ] ℂ) (q x : A) (hq : star q = q)
    (hx : 0 ≤ x) (t : ℝ) (ht : 0 < t) :
    (b x).re ≤ (1 + t) * (b (q * x * q)).re +
      (1 + t⁻¹) * (b ((1 - q) * x * (1 - q))).re := by
  let c := 1 - q
  change (b x).re ≤ (1 + t) * (b (q * x * q)).re + (1 + t⁻¹) * (b (c * x * c)).re
  have hc : star c = c := by simp only [c, star_sub, star_one, hq]
  have hstar : star ((t : ℂ) • q - c) = (t : ℂ) • q - c := by
    rw [star_sub, star_smul, hq, hc]
    change (starRingEnd ℂ) (t : ℂ) • q - c = _
    rw [Complex.conj_ofReal]
  have hquad : star ((t : ℂ) • q - c) * x * ((t : ℂ) • q - c) =
      (t : ℂ) ^ 2 • (q * x * q) - (t : ℂ) • (q * x * c) -
        (t : ℂ) • (c * x * q) + c * x * c := by
    rw [hstar, pow_two]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    abel
  have hp := value_nonneg b (star_left_conjugate_nonneg hx ((t : ℂ) • q - c))
  rw [hquad] at hp
  simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp
  have hn : t * ((b (q * x * c)).re + (b (c * x * q)).re) ≤
      t * (t * (b (q * x * q)).re + t⁻¹ * (b (c * x * c)).re) := by
    calc
      _ = t * (b (q * x * c)).re + t * (b (c * x * q)).re := mul_add ..
      _ ≤ t ^ 2 * (b (q * x * q)).re + (b (c * x * c)).re := by linarith only [hp]
      _ = _ := by rw [mul_add, ← mul_assoc t t, ← pow_two, ← mul_assoc t t⁻¹,
        mul_inv_cancel₀ ht.ne', one_mul]
  have hcross := le_of_mul_le_mul_left hn ht
  have he : x = q * x * q + q * x * c + c * x * q + c * x * c := calc
    x = (q + c) * x * (q + c) := by
      have hqc : q + c = 1 := by dsimp [c]; abel
      rw [hqc, one_mul, mul_one]
    _ = _ := by noncomm_ring
  have he' := congrArg (fun y ↦ (b y).re) he
  simp only [map_add, Complex.add_re] at he'
  linarith only [hcross, he', show
    (1 + t) * (b (q * x * q)).re + (1 + t⁻¹) * (b (c * x * c)).re =
    (b (q * x * q)).re + t * (b (q * x * q)).re +
      t⁻¹ * (b (c * x * c)).re + (b (c * x * c)).re by ring]

/-- A constructive positive correction for each grouped fine cell.
It requires no Jordan decomposition of the difference of aggregate maps. -/
def cellCorrection (a b : A →ₚ[ℂ] ℂ) (q : A) (t : ℝ) (ht : 0 < t) :
    A →ₚ[ℂ] ℂ :=
  compressed a q +
    scaled (compressed b (1 - q)) (1 + t⁻¹) (add_nonneg zero_le_one (inv_nonneg.mpr ht.le)) +
    scaled (compressed b q) t ht.le

/-- The correction majorizes the change in the positive scalar map on positive inputs. -/
theorem cellCorrection_dominates (p m a b : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x : A, p x - m x = a x - b x) (q : A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : p q = 0) (hm : m (1 - q) = 0)
    (t : ℝ) (ht : 0 < t) {x : A} (hx : 0 ≤ x) :
    a x ≤ (p + cellCorrection a b q t ht) x := by
  have hq := (IsSelfAdjoint.of_nonneg hq0).star_eq
  have hc : star (1 - q) = 1 - q := by rw [star_sub, star_one, hq]
  have hpL := (ExpectationGapCompression.null_effect_mul p hq0 hq1 hp).1
  obtain ⟨hmL, hmR⟩ := ExpectationGapCompression.null_effect_mul m (sub_nonneg.mpr hq1)
    (sub_le_self 1 hq0) hm
  have hL (y : A) : m (q * y) = m y := by
    have h := hmL y
    rw [sub_mul, one_mul, map_sub, sub_eq_zero] at h
    exact h.symm
  have hR (y : A) : m (y * q) = m y := by
    have h := hmR y
    rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h
    exact h.symm
  have hqsplit := hsplit (q * x * q)
  have hp0 : p (q * x * q) = 0 := by rw [mul_assoc]; exact hpL _
  rw [hp0, hR, hL] at hqsplit
  have h1 := congrArg Complex.re (hsplit x)
  have h2 := congrArg Complex.re hqsplit
  simp only [Complex.sub_re, Complex.zero_re] at h1 h2
  have hy := weighted_corner_bound b q x hq hx t ht
  apply value_le_of_re_le hx
  simp only [cellCorrection, add_apply, scaled_apply, compressed_apply, hq, hc, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [h1, h2, hy, show (1 + t) * (b (q * x * q)).re =
    (b (q * x * q)).re + t * (b (q * x * q)).re by ring]

/-- The correction costs only the negative mass excess and a tunable part of the total mass. -/
theorem cellCorrection_mass (p m a b : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x : A, p x - m x = a x - b x) (q : A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : p q = 0) (hm : m (1 - q) = 0)
    (t : ℝ) (ht : 0 < t) :
    mass (cellCorrection a b q t ht) ≤ (1 + t⁻¹) * gap m b + t * mass b := by
  have hc0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hc1 : 1 - q ≤ 1 := sub_le_self _ hq0
  have ha := mass_compressed_le a q hq0 hq1
  have hb := mass_compressed_le b (1 - q) hc0 hc1
  have hq : mass (compressed b q) ≤ mass b := (mass_compressed_le b q hq0 hq1).trans
    ((Complex.le_def.mp (b.monotone' hq1)).1)
  have hcoef : 0 ≤ 1 + t⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr ht.le)
  have hg := gap_identity p m a b hsplit q hp hm
  simp only [cellCorrection, mass_add, mass_scaled]
  calc
    _ ≤ (a q).re + (1 + t⁻¹) * (b (1 - q)).re + t * mass b :=
      add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb hcoef))
        (mul_le_mul_of_nonneg_left hq ht.le)
    _ = gap m b + t⁻¹ * (b (1 - q)).re + t * mass b := by rw [hg]; ring
    _ ≤ _ := by
      have hb' : (b (1 - q)).re ≤ gap m b := by
        rw [hg]
        exact le_add_of_nonneg_right (value_nonneg a hq0)
      rw [add_mul, one_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr ht.le))) le_rfl

/-- Sum the positive corrections over the coarse cells. -/
def Refines.correction {C Q : Partition A} (R : Refines C Q) (t : ℝ) (ht : 0 < t) :
    A →ₚ[ℂ] ℂ :=
  ∑ i, cellCorrection (R.groupPlus i) (R.groupMinus i) (C.piece i).cut t ht

/-- The common positive dominator of coarse and fine positive sums. -/
def Refines.dominator {C Q : Partition A} (R : Refines C Q) (t : ℝ) (ht : 0 < t) :
    A →ₚ[ℂ] ℂ := C.positive + R.correction t ht

/-- Pointwise positive domination of the fixed coarse state. -/
theorem Refines.coarse_le_dominator {C Q : Partition A} (R : Refines C Q) (t : ℝ) (ht : 0 < t)
    (x : A) (hx : 0 ≤ x) : C.positive x ≤ R.dominator t ht x :=
  le_add_of_nonneg_right ((R.correction t ht).map_nonneg hx)

/-- Pointwise positive domination of the entire fine ensemble. -/
theorem Refines.fine_le_dominator {C Q : Partition A} (R : Refines C Q) (t : ℝ) (ht : 0 < t)
    (x : A) (hx : 0 ≤ x) : Q.positive x ≤ R.dominator t ht x := by
  rw [← R.sum_groupPlus]
  simp only [dominator, correction, Partition.positive, add_apply, sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ cellCorrection_dominates _ _ _ _ (R.group_split i)
    _ (C.piece i).cut_nonneg (C.piece i).cut_le_one (C.piece i).plus_cut_zero
    (C.piece i).minus_compl_zero t ht hx

omit [StarOrderedRing A] in
/-- Every cell is dominated by the sum of the positive cells. -/
theorem Partition.cellPlus_le_positive (Q : Partition A) (i : Fin Q.size)
    (x : A) (hx : 0 ≤ x) : (Q.piece i).plus x ≤ Q.positive x := by
  rw [Partition.positive, sum_apply]
  exact Finset.single_le_sum (fun j _ ↦ (Q.piece j).plus.map_nonneg hx) (Finset.mem_univ i)

/-- The dominator adds at most a tunable amount of mass to the coarse map. -/
theorem Refines.dominator_excess {C Q : Partition A} (R : Refines C Q) (t : ℝ) (ht : 0 < t) :
    mass (R.dominator t ht) - mass C.positive ≤
      (1 + t⁻¹) * (Q.negativeMass - C.negativeMass) + t * Q.negativeMass := by
  have h (i : Fin C.size) := cellCorrection_mass _ _ _ _ (R.group_split i) _
    (C.piece i).cut_nonneg (C.piece i).cut_le_one (C.piece i).plus_cut_zero
    (C.piece i).minus_compl_zero t ht
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, R.total_gap, R.sum_groupMinus_mass] at hs
  rw [dominator, mass_add, add_sub_cancel_left, correction, mass_sum]
  exact hs

private theorem choose_small_correction {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ t d : ℝ, 0 < t ∧ 0 < d ∧ (1 + t⁻¹) * d + t * M ≤ ε := by
  let t := (ε / 2) / (M + 1)
  have hM' : 0 < M + 1 := by linarith
  have ht : 0 < t := div_pos (half_pos hε) hM'
  have htm : t * M ≤ ε / 2 := calc
    _ ≤ t * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ = _ := div_mul_cancel₀ _ hM'.ne'
  let d := (ε / 2) / (1 + t⁻¹)
  have hcoef : 0 < 1 + t⁻¹ := by positivity
  have hd : 0 < d := div_pos (half_pos hε) hcoef
  have hdm : (1 + t⁻¹) * d = ε / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hcoef.ne'
  exact ⟨t, d, ht, hd, by linarith⟩

/-- One coarse positive map `θ` works for every refinement. For each
fine ensemble, a common positive dominator `ω` exceeds `θ` in mass
by at most `ε`, and has mass at most `M + ε`. These are precisely
the order and mass hypotheses of the fixed-state ensemble transfer. -/
theorem choose_coarse_dominating_ensembles {I : Type*} [Nonempty I] (Q : I → Partition A)
    {M ε : ℝ} (hM : ∀ i, (Q i).signedBudget ≤ M) (hε : 0 < ε) :
    ∃ coarse : I, let θ := (Q coarse).positive
      mass θ ≤ M ∧
      ∀ (fine : I) (_R : Refines (Q coarse) (Q fine)),
        ‖bounded (Q fine).positive - bounded θ‖ ≤ ε ∧
        ∃ ω : A →ₚ[ℂ] ℂ,
          (∀ x : A, 0 ≤ x → θ x ≤ ω x) ∧
          (∀ x : A, 0 ≤ x → (Q fine).positive x ≤ ω x) ∧
          (∀ (i : Fin (Q fine).size) (x : A), 0 ≤ x → ((Q fine).piece i).plus x ≤ ω x) ∧
          mass ω - mass θ ≤ ε ∧ mass ω ≤ M + ε := by
  have hneg (i : I) : (Q i).negativeMass ≤ M := (Q i).negativeMass_le_budget.trans (hM i)
  have hM0 : 0 ≤ M := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact (mass_nonneg (Q i).positive).trans ((Q i).positiveMass_le_budget.trans (hM i))
  obtain ⟨d₁, hd₁, hmod⟩ := choose_small_modulus M hε
  obtain ⟨t, d₂, ht, hd₂, hcorr⟩ := choose_small_correction hM0 hε
  obtain ⟨coarse, hcoarse⟩ := choose_coarse_negative_budget Q hneg (lt_min hd₁ hd₂)
  have hcMass := (Q coarse).positiveMass_le_budget.trans (hM coarse)
  refine ⟨coarse, hcMass, fun fine R ↦ ⟨?_, ?_⟩⟩
  · exact (R.uniform_norm_bound ((hcoarse fine).trans (min_le_left d₁ d₂)) (hneg fine)).trans hmod
  let ω := R.dominator t ht
  have hexcess : mass ω - mass (Q coarse).positive ≤ ε := calc
    _ ≤ (1 + t⁻¹) * ((Q fine).negativeMass - (Q coarse).negativeMass) +
        t * (Q fine).negativeMass := R.dominator_excess t ht
    _ ≤ (1 + t⁻¹) * d₂ + t * M := add_le_add
      (mul_le_mul_of_nonneg_left ((hcoarse fine).trans (min_le_right d₁ d₂)) (by positivity))
      (mul_le_mul_of_nonneg_left (hneg fine) ht.le)
    _ ≤ _ := hcorr
  exact ⟨ω, R.coarse_le_dominator t ht, R.fine_le_dominator t ht,
    fun i x hx ↦ ((Q fine).cellPlus_le_positive i x hx).trans (R.fine_le_dominator t ht x hx),
    hexcess, by linarith⟩

/-- All positive refinements can be transferred to the same coarse
functional. The retained score loses at most `2 * √((M + ε) * ε)`
for arbitrary nonnegative tests whose sum is bounded by one. -/
theorem choose_coarse_and_transfer {I : Type*} [Nonempty I] (Q : I → Partition A)
    {M ε : ℝ} (hM : ∀ i, (Q i).signedBudget ≤ M) (hε : 0 < ε) :
    ∃ coarse : I, let θ := (Q coarse).positive
      mass θ ≤ M ∧
      ∀ (fine : I) (_R : Refines (Q coarse) (Q fine)) (r : Fin (Q fine).size → A),
        (∀ j, 0 ≤ r j) → (∑ j, r j) ≤ 1 →
        ∃ b : Fin (Q fine).size → A →ₚ[ℂ] ℂ,
          Candidate2DominatedGNS.DominatedBy (∑ j, b j) θ ∧
          ‖(∑ j, b j (r j)) - ∑ j, ((Q fine).piece j).plus (r j)‖ ≤
            2 * Real.sqrt ((M + ε) * ε) ∧
          (∑ j, ((Q fine).piece j).plus (r j)).re - 2 * Real.sqrt ((M + ε) * ε) ≤
            (∑ j, b j (r j)).re := by
  obtain ⟨coarse, hmass, hrefine⟩ := choose_coarse_dominating_ensembles Q hM hε
  refine ⟨coarse, hmass, fun fine R r hr0 hr1 ↦ ?_⟩
  obtain ⟨_, ω, hθ, hsum, hφ, hexcess, hω⟩ := hrefine fine R
  let θ := (Q coarse).positive
  let φ := fun j : Fin (Q fine).size ↦ ((Q fine).piece j).plus
  let s := (Finset.univ : Finset (Fin (Q fine).size))
  let b j := Candidate2EnsembleTransfer.transferred ω θ (φ j) hθ (hφ j)
  obtain ⟨hK0, hK1⟩ := Candidate2EnsembleTransfer.ensembleTest_effect ω s φ hφ r
    (fun j _ ↦ hr0 j) hr1
  have herr : ‖(∑ j, b j (r j)) - ∑ j, φ j (r j)‖ ≤ 2 * Real.sqrt ((M + ε) * ε) :=
    Candidate2EnsembleTransfer.transferred_aggregate_error ω s θ hθ φ hφ r hK0 hK1 hω hexcess
  refine ⟨b, Candidate2EnsembleTransfer.transferred_sum_dominated ω s θ hθ φ hφ hsum, herr, ?_⟩
  have hreal : ((∑ j, φ j (r j)) - ∑ j, b j (r j)).re ≤ 2 * Real.sqrt ((M + ε) * ε) :=
    (Complex.re_le_norm _).trans (by rwa [norm_sub_rev])
  rw [Complex.sub_re] at hreal
  exact sub_le_comm.mp hreal

end Candidate2FiniteCoarse
