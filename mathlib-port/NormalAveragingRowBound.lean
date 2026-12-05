import OperatorTelescope
import RectangularObservation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-!
# Norm bounds for the finite gliding-hump rectangle

The row and the weighted column act on genuine finite Hilbert ℓ²-sums.
Their Gram identities use column normalization and the telescoping square
bound for the positive gaps. The scalar budget is obtained by testing
their product against a bounded scalar functional.
-/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace ExpectationGap.NormalAveragingRowBound

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A one-row rectangle on the finite Hilbert ℓ²-sum. -/
def row {I : Type*} [Fintype I] (r : I → H →L[ℂ] H) :
    (PiLp 2 fun _ : I => H) →L[ℂ] H :=
  ∑ i, (r i).comp (PiLp.proj 2 (fun _ : I => H) i)

/-- A one-column rectangle into the finite Hilbert ℓ²-sum. -/
def column {I : Type*} [Fintype I] (c : I → H →L[ℂ] H) :
    H →L[ℂ] (PiLp 2 fun _ : I => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi c)

omit [CompleteSpace H] in
@[simp] theorem row_apply {I : Type*} [Fintype I] (r : I → H →L[ℂ] H)
    (u : PiLp 2 fun _ : I => H) :
    row r u = ∑ i, r i (u i) := by
  simp only [row, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

omit [CompleteSpace H] in
@[simp] theorem column_apply {I : Type*} [Fintype I] (c : I → H →L[ℂ] H) (u : H) (i : I) :
    column c u i = c i u := rfl

omit [CompleteSpace H] in
theorem row_comp_column {I : Type*} [Fintype I] (r c : I → H →L[ℂ] H) :
    (row r).comp (column c) = ∑ i, r i * c i := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, row_apply, column_apply, sum_apply,
    ContinuousLinearMap.mul_def]

theorem adjoint_row {I : Type*} [Fintype I] (r : I → H →L[ℂ] H) :
    (row r).adjoint = column (fun i => star (r i)) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [PiLp.inner_apply, row_apply]
  simp only [column_apply, inner_sum, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem adjoint_column {I : Type*} [Fintype I] (c : I → H →L[ℂ] H) :
    (column c).adjoint = row (fun i => star (c i)) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [PiLp.inner_apply, row_apply]
  simp only [column_apply, sum_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]

/-- Concatenate the rows `[d_j (a_i^j)*]`, with an independent length for each window. -/
def gapRow (d : J → H →L[ℂ] H) (a : (j : J) → I j → H →L[ℂ] H) :
    (PiLp 2 fun _ : Sigma I => H) →L[ℂ] H :=
  row (fun ji : Sigma I => d ji.1 * star (a ji.1 ji.2))

/-- Concatenate the columns `[α_j a_i^j]` into the same Hilbert sum. -/
def weightedColumn (a : (j : J) → I j → H →L[ℂ] H) (α : J → ℂ) :
    H →L[ℂ] (PiLp 2 fun _ : Sigma I => H) :=
  column (fun ji : Sigma I => α ji.1 • a ji.1 ji.2)

theorem gapRow_gram (d : J → H →L[ℂ] H) (a : (j : J) → I j → H →L[ℂ] H)
    (hd : ∀ j, star (d j) = d j) (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1) :
    (gapRow d a).comp (gapRow d a).adjoint = ∑ j, d j ^ 2 := by
  unfold gapRow
  rw [adjoint_row, row_comp_column, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i : I j, (d j * star (a j i)) * star (d j * star (a j i))) =
        d j * (∑ i : I j, star (a j i) * a j i) * d j := by
      simp only [star_mul, star_star, hd j, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = d j ^ 2 := by rw [ha j, mul_one, pow_two]

private theorem star_mul_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

theorem weightedColumn_gram (a : (j : J) → I j → H →L[ℂ] H) (α : J → ℂ)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1) :
    (weightedColumn a α).adjoint.comp (weightedColumn a α) =
      ((∑ j, ‖α j‖ ^ 2 : ℝ) : ℂ) • 1 := by
  unfold weightedColumn
  rw [adjoint_column, row_comp_column, Fintype.sum_sigma]
  change (∑ j, ∑ i : I j, star (α j • a j i) * (α j • a j i)) = _
  simp only [star_smul, smul_mul_smul_comm, star_mul_complex]
  simp_rw [← Finset.smul_sum, ha]
  rw [Complex.ofReal_sum, Finset.sum_smul]

theorem norm_gapRow_le_one (d : J → H →L[ℂ] H) (a : (j : J) → I j → H →L[ℂ] H)
    (hd : ∀ j, 0 ≤ d j) (hd₂ : ∑ j, d j ^ 2 ≤ 1)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1) :
    ‖gapRow d a‖ ≤ 1 := by
  have hs : ∀ j, star (d j) = d j := fun j => (IsSelfAdjoint.of_nonneg (hd j)).star_eq
  have hs₂ : 0 ≤ ∑ j, d j ^ 2 := Finset.sum_nonneg fun j _ => by
    simpa only [pow_two, hs j] using star_mul_self_nonneg (d j)
  have hg := ContinuousLinearMap.norm_adjoint_comp_self (gapRow d a).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, gapRow_gram d a hs ha,
    LinearIsometryEquiv.norm_map, ← pow_two] at hg
  have hn : ‖(∑ j, d j ^ 2)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hd₂ hs₂).trans ContinuousLinearMap.norm_id_le
  have hsq : ‖gapRow d a‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [← hg, one_pow]
    exact hn
  exact (sq_le_sq₀ (norm_nonneg (gapRow d a)) zero_le_one).mp hsq

theorem norm_weightedColumn_le (a : (j : J) → I j → H →L[ℂ] H) (α : J → ℂ)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1) :
    ‖weightedColumn a α‖ ≤ Real.sqrt (∑ j, ‖α j‖ ^ 2) := by
  have hs : 0 ≤ ∑ j, ‖α j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg := ContinuousLinearMap.norm_adjoint_comp_self (weightedColumn a α)
  rw [weightedColumn_gram a α ha, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs,
    ← pow_two] at hg
  apply (Real.le_sqrt (norm_nonneg (weightedColumn a α)) hs).mpr
  rw [← hg]
  exact mul_le_of_le_one_right hs ContinuousLinearMap.norm_id_le

/-- Apply a scalar functional to the ordinary one-sided sum in each window. -/
def observation (a : (j : J) → I j → H →L[ℂ] H) (b : Sigma I → H →L[ℂ] H)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) (j : J) : ℂ :=
  ψ (∑ i : I j, b ⟨j, i⟩ * a j i)

omit [CompleteSpace H] in
theorem weighted_observation_eq (a : (j : J) → I j → H →L[ℂ] H)
    (b : Sigma I → H →L[ℂ] H) (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) (α : J → ℂ) :
    (∑ j, α j * observation a b ψ j) = ψ ((row b).comp (weightedColumn a α)) := by
  have hcomp : (row b).comp (weightedColumn a α) =
      ∑ j, α j • (∑ i : I j, b ⟨j, i⟩ * a j i) := by
    unfold weightedColumn
    rw [row_comp_column, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_smul_comm, Finset.smul_sum]
  rw [hcomp, map_sum]
  simp only [observation, map_smul, smul_eq_mul]

theorem norm_weighted_observation_le (a : (j : J) → I j → H →L[ℂ] H)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1)
    (b : Sigma I → H →L[ℂ] H) (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) (α : J → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ‖row b‖ ≤ C) :
    ‖∑ j, α j * observation a b ψ j‖ ≤ (‖ψ‖ * C) * Real.sqrt (∑ j, ‖α j‖ ^ 2) := by
  rw [weighted_observation_eq]
  calc
    _ ≤ ‖ψ‖ * ‖(row b).comp (weightedColumn a α)‖ := ψ.le_opNorm _
    _ ≤ ‖ψ‖ * (‖row b‖ * ‖weightedColumn a α‖) :=
      mul_le_mul_of_nonneg_left ((row b).opNorm_comp_le _) (norm_nonneg _)
    _ ≤ ‖ψ‖ * (C * Real.sqrt (∑ j, ‖α j‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb (norm_weightedColumn_le a α ha)
        (norm_nonneg (weightedColumn a α)) hC) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Test the weighted bound against the conjugate of the actual scalar observations. -/
theorem square_observation_le (a : (j : J) → I j → H →L[ℂ] H)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1)
    (b : Sigma I → H →L[ℂ] H) (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ‖row b‖ ≤ C) :
    ∑ j, ‖observation a b ψ j‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 := by
  let z : J → ℂ := observation a b ψ
  let Q : ℝ := ∑ j, ‖z j‖ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : (∑ j, star (z j) * z j) = (Q : ℂ) := by
    simp only [Q, star_mul_complex, Complex.ofReal_sum]
  have h := norm_weighted_observation_le a ha b ψ (fun j => star (z j)) hC hb
  change ‖∑ j, star (z j) * z j‖ ≤ (‖ψ‖ * C) * Real.sqrt (∑ j, ‖star (z j)‖ ^ 2) at h
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hQ] at h
  simp only [norm_star] at h
  change Q ≤ (‖ψ‖ * C) * Real.sqrt Q at h
  change Q ≤ (‖ψ‖ * C) ^ 2
  by_cases h0 : Q = 0
  · rw [h0]
    exact sq_nonneg _
  have hpos : 0 < Real.sqrt Q := Real.sqrt_pos.2 (lt_of_le_of_ne hQ (Ne.symm h0))
  have hsq := Real.sq_sqrt hQ
  have hmul : Real.sqrt Q * Real.sqrt Q ≤ (‖ψ‖ * C) * Real.sqrt Q := by
    rw [← sq, hsq]
    exact h
  have ht : Real.sqrt Q ≤ ‖ψ‖ * C := le_of_mul_le_mul_right hmul hpos
  exact hsq.symm.le.trans (pow_le_pow_left₀ hpos.le ht 2)

/-- The cb row test is only needed at the one concatenated row. The entries
of `b` are the images of the entries of `gapRow d a` in the application. -/
theorem square_observation_of_rowAmplification (d : J → H →L[ℂ] H)
    (a : (j : J) → I j → H →L[ℂ] H) (b : Sigma I → H →L[ℂ] H)
    (hd : ∀ j, 0 ≤ d j) (hd₂ : ∑ j, d j ^ 2 ≤ 1)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hAmp : ‖row b‖ ≤ C * ‖gapRow d a‖) :
    ∑ j, ‖observation a b ψ j‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 :=
  square_observation_le a ha b ψ hC <|
    hAmp.trans (mul_le_of_le_one_right hC (norm_gapRow_le_one d a hd hd₂ ha))

/-- A single row realized using the general rectangular operator. -/
abbrev oneRowRectangle {K : Type*} [Fintype K] (r : K → H →L[ℂ] H) :=
  ExpectationGap.RectangularObservation.rectangle (fun _ : Unit => r)

omit [CompleteSpace H] in
/-- The row is the one-row case of the explicit rectangular realization. -/
theorem norm_row_eq_rectangle {K : Type*} [Fintype K] (r : K → H →L[ℂ] H) :
    ‖row r‖ = ‖oneRowRectangle r‖ := by
  let R := oneRowRectangle r
  have hp (x : PiLp 2 fun _ : K => H) : ‖R x‖ = ‖row r x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp [R, ExpectationGap.RectangularObservation.rectangle_apply]
  apply le_antisymm
  · refine (row r).opNorm_le_bound (norm_nonneg R) fun x => ?_
    rw [← hp]
    exact R.le_opNorm x
  · refine R.opNorm_le_bound (norm_nonneg (row r)) fun x => ?_
    rw [hp]
    exact (row r).le_opNorm x

/-- A bound on the rectangular amplification, in the notation of the concrete
ℓ² rectangle module, gives the required square budget for scalar windows. -/
theorem square_observation_of_rectangleAmplification (d : J → H →L[ℂ] H)
    (a : (j : J) → I j → H →L[ℂ] H) (b : Sigma I → H →L[ℂ] H)
    (hd : ∀ j, 0 ≤ d j) (hd₂ : ∑ j, d j ^ 2 ≤ 1)
    (ha : ∀ j, ∑ i : I j, star (a j i) * a j i = 1)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hAmp : ‖oneRowRectangle b‖ ≤ C *
      ‖oneRowRectangle (fun ji : Sigma I => d ji.1 * star (a ji.1 ji.2))‖) :
    ∑ j, ‖observation a b ψ j‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 := by
  apply square_observation_of_rowAmplification d a b hd hd₂ ha ψ hC
  unfold gapRow
  rwa [norm_row_eq_rectangle, norm_row_eq_rectangle]

/-- For a monotone sequence of cuts in an arbitrary preorder, the existing
telescoping theorem supplies the input row bound directly from the two
effect endpoints. The chosen cuts do not need to be cofinal. -/
theorem square_observation_of_effect_windows {ι : Type*} [Preorder ι] {n : ℕ}
    {L : Fin n → Type*} [∀ j, Fintype (L j)]
    (e : ι → H →L[ℂ] H) (he : Antitone e) (u : Fin (n + 1) → ι) (hu : Monotone u)
    (hlast : 0 ≤ e (u (Fin.last n))) (hfirst : e (u 0) ≤ 1)
    (a : (j : Fin n) → L j → H →L[ℂ] H) (b : Sigma L → H →L[ℂ] H)
    (ha : ∀ j, ∑ i : L j, star (a j i) * a j i = 1)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hAmp : ‖row b‖ ≤ C * ‖gapRow (fun j => e (u j.castSucc) - e (u j.succ)) a‖) :
    ∑ j, ‖observation a b ψ j‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 := by
  have hd (j : Fin n) : 0 ≤ e (u j.castSucc) - e (u j.succ) :=
    sub_nonneg.mpr (he (hu (Fin.castSucc_le_succ j)))
  have hsq := Candidate2Telescope.adjacent_square_budget
    (e ∘ u) (he.comp_monotone hu) hlast hfirst
  exact square_observation_of_rowAmplification _ a b hd (hsq.1.trans hsq.2) ha ψ hC hAmp

end ExpectationGap.NormalAveragingRowBound
