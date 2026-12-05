import ColumnOrbitCompactness

/-!
# Rectangular bounds are preserved by finite normalized right columns

The diagonal column on the genuine Hilbert ℓ² product is an isometry.
Its adjoint controls the amplified input block, and the corresponding
target column controls the amplified output. No normality or completely
bounded factorization theorem is needed.
-/

open Set
open scoped BigOperators InnerProductSpace

namespace ExpectationGap.ColumnRectangularBound

open ColumnOrbit PointwiseWOT RectangularObservation

section Reindex

variable {m n m' n' E F : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The block operator under simultaneous reindexing is conjugated by the
corresponding linear isometric equivalences (different on source and target). -/
theorem rectangle_reindex (e : m ≃ m') (d : n ≃ n') (X : m → n → E →L[ℂ] F) :
    rectangle (fun i k => X (e.symm i) (d.symm k)) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ F e : _ →L[ℂ] _).comp
        ((rectangle X).comp (LinearIsometryEquiv.piLpCongrLeft 2 ℂ E d.symm : _ →L[ℂ] _)) := by
  apply ContinuousLinearMap.ext
  intro u
  ext i
  rw [rectangle_apply]
  change (∑ k : n', X (e.symm i) (d.symm k) (u k)) =
    rectangle X (LinearIsometryEquiv.piLpCongrLeft 2 ℂ E d.symm u) (e.symm i)
  rw [rectangle_apply]
  exact Fintype.sum_equiv d.symm _ _ fun k => by
    change X (e.symm i) (d.symm k) (u k) =
      X (e.symm i) (d.symm k) (u (d (d.symm k)))
    rw [d.apply_symm_apply]

/-- The norm of a concrete rectangular operator is independent of its
finite-index labelling. -/
theorem norm_rectangle_reindex (e : m ≃ m') (d : n ≃ n')
    (X : m → n → E →L[ℂ] F) :
    ‖rectangle (fun i k => X (e.symm i) (d.symm k))‖ = ‖rectangle X‖ := by
  rw [rectangle_reindex]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp _ _).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _)

end Reindex

section Column

variable {ι n H : Type*} [Fintype ι] [Fintype n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The repeated diagonal column implementing uⱼ ↦ (Aᵢuⱼ)ᵢⱼ. -/
noncomputable def diagonalColumn (A : ι → H →L[ℂ] H) :
    PiLp 2 (fun _ : n => H) →L[ℂ] PiLp 2 (fun _ : ι × n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι × n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ij => (A ij.1).comp (PiLp.proj 2 _ ij.2))

omit [Fintype ι] [Fintype n] in
@[simp] theorem diagonalColumn_apply (A : ι → H →L[ℂ] H)
    (u : PiLp 2 (fun _ : n => H)) (ij : ι × n) :
    diagonalColumn A u ij = A ij.1 (u ij.2) := rfl

variable [CompleteSpace H]

/-- The repeated row sending v to Σᵢ Aᵢ* vᵢⱼ in coordinate j. -/
noncomputable def diagonalRow (A : ι → H →L[ℂ] H) :
    PiLp 2 (fun _ : ι × n => H) →L[ℂ] PiLp 2 (fun _ : n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ∑ i : ι, (star (A i)).comp (PiLp.proj 2 _ (i, j)))

omit [Fintype n] in
@[simp] theorem diagonalRow_apply (A : ι → H →L[ℂ] H)
    (u : PiLp 2 (fun _ : ι × n => H)) (j : n) :
    diagonalRow A u j = ∑ i : ι, star (A i) (u (i, j)) := by
  change (∑ i : ι, (star (A i)).comp (PiLp.proj 2 (fun _ : ι × n => H) (i, j))) u = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- The concrete diagonal row is the Hilbert-space adjoint of the column. -/
theorem diagonalRow_eq_adjoint (A : ι → H →L[ℂ] H) :
    diagonalRow (n := n) A = (diagonalColumn A).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  simp only [PiLp.inner_apply, diagonalRow_apply, sum_inner, diagonalColumn_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    Fintype.sum_prod_type_right]

omit [Fintype n] in
/-- Normalization gives column-adjoint times column equal to the identity
at every finite dimension, including the zero-dimensional case. -/
theorem diagonalRow_comp_diagonalColumn (A : ι → H →L[ℂ] H)
    (hA : ∑ i, star (A i) * A i = 1) :
    (diagonalRow (n := n) A).comp (diagonalColumn A) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  ext j
  simp only [ContinuousLinearMap.comp_apply, diagonalRow_apply, diagonalColumn_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  simpa only [sum_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using DFunLike.congr_fun hA (u j)

/-- A normalized column is isometric on every Hilbert ℓ² sum. -/
theorem norm_diagonalColumn_apply (A : ι → H →L[ℂ] H) (hA : ∑ i, star (A i) * A i = 1)
    (u : PiLp 2 (fun _ : n => H)) :
    ‖diagonalColumn A u‖ = ‖u‖ := by
  exact (diagonalColumn A).norm_map_iff_adjoint_comp_self.mpr
    ((diagonalRow_eq_adjoint (n := n) A) ▸ diagonalRow_comp_diagonalColumn A hA) u

set_option maxHeartbeats 800000 in
theorem norm_diagonalColumn_le_one (A : ι → H →L[ℂ] H)
    (hA : ∑ i, star (A i) * A i = 1) :
    ‖diagonalColumn (n := n) A‖ ≤ 1 :=
  (diagonalColumn (n := n) A).opNorm_le_bound zero_le_one fun u => by
    simpa only [one_mul] using (norm_diagonalColumn_apply A hA u).le

theorem norm_diagonalRow_le_one (A : ι → H →L[ℂ] H)
    (hA : ∑ i, star (A i) * A i = 1) :
    ‖diagonalRow (n := n) A‖ ≤ 1 := by
  rw [diagonalRow_eq_adjoint, LinearIsometryEquiv.norm_map]
  exact norm_diagonalColumn_le_one A hA

end Column

section Concrete

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : VonNeumannAlgebra G} {M : VonNeumannAlgebra H}

local notation "PW" => N.toStarSubalgebra → (H →WOT[ℂ] H)
local notation "FC" => RightColumn M.toStarSubalgebra

omit [CompleteSpace H] in
/-- Fin-indexed bounds imply the identical inequalities for matrices
indexed by any finite types (no change of either operator norm). -/
theorem rectangularBound_of_finite {f : PW} {C : ℝ} (hf : RectangularBound C f)
    {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n N.toStarSubalgebra) :
    ‖(rectangularTest B f).toCLM‖ ≤
      C * ‖rectangle fun i k => (B i k : G →L[ℂ] G)‖ := by
  let e := Fintype.equivFin m
  let d := Fintype.equivFin n
  have h := hf (Fintype.card m) (Fintype.card n) (fun i k => B (e.symm i) (d.symm k))
  change ‖rectangle (fun i k => (f (B (e.symm i) (d.symm k))).toCLM)‖ ≤
    C * ‖rectangle (fun i k => (B (e.symm i) (d.symm k) : G →L[ℂ] G))‖ at h
  rw [norm_rectangle_reindex e d (fun i k => (f (B i k)).toCLM),
    norm_rectangle_reindex e d (fun i k => (B i k : G →L[ℂ] G))] at h
  exact h

variable (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

/-- Normalize after any complex unital star representation. -/
theorem normalized_map {P : Type*} [Ring P] [StarRing P] [Algebra ℂ P] [StarModule ℂ P]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : P →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : RightColumn P) :
    ∑ i : a.Index, star (ρ (a.entry i)) * ρ (a.entry i) = 1 := by
  simpa only [map_sum, map_mul, map_star, map_one] using congrArg ρ a.normalized

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The rectangular input block formed by horizontally concatenating
every right-shifted test matrix. -/
noncomputable def inputBlock (a : FC) (B : Matrix m n N.toStarSubalgebra) :
    Matrix m (a.Index × n) N.toStarSubalgebra :=
  fun i kj => B i kj.2 * j (star (a.entry kj.1))

omit [Fintype m] in
/-- The input block is the original operator followed on the right by
the adjoint of the normalized source column. -/
theorem inputBlock_factor (a : FC) (B : Matrix m n N.toStarSubalgebra) :
    rectangle (fun i k => (inputBlock j a B i k : G →L[ℂ] G)) =
      (rectangle fun i k => (B i k : G →L[ℂ] G)).comp
        (diagonalRow fun i => (j (a.entry i) : G →L[ℂ] G)) := by
  let ρ := N.toStarSubalgebra.subtype
  change rectangle (fun i k => ρ (inputBlock j a B i k)) =
    (rectangle fun i k => ρ (B i k)).comp (diagonalRow fun i => ρ (j (a.entry i)))
  apply ContinuousLinearMap.ext
  intro u
  ext i
  simp only [rectangle_apply, ContinuousLinearMap.comp_apply, Fintype.sum_prod_type_right,
    diagonalRow_apply, map_sum, inputBlock, map_mul, map_star, mul_apply_eq_comp]

/-- Enlarging the input test in this way does not increase its norm. -/
theorem norm_inputBlock_le (a : FC) (B : Matrix m n N.toStarSubalgebra) :
    ‖rectangle (fun i k => (inputBlock j a B i k : G →L[ℂ] G))‖ ≤
      ‖rectangle fun i k => (B i k : G →L[ℂ] G)‖ := by
  let ρ := N.toStarSubalgebra.subtype.comp j
  have hnorm := norm_diagonalRow_le_one (n := n) (fun i => ρ (a.entry i)) (normalized_map ρ a)
  have hrow : ‖diagonalRow (n := n) (fun i => (j (a.entry i) : G →L[ℂ] G))‖ ≤ 1 := hnorm
  rw [inputBlock_factor]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left hrow (norm_nonneg _)).trans_eq (mul_one _)

omit [Fintype m] in
/-- The rectangular test of the averaged function factors as the
rectangular test on the enlarged input, followed on the right by the
normalized target column. This identity holds even for nonlinear f. -/
theorem rectangularTest_step_factor (a : FC) (B : Matrix m n N.toStarSubalgebra) (f : PW) :
    (rectangularTest B (step j a f)).toCLM =
      (rectangularTest (inputBlock j a B) f).toCLM.comp
        (diagonalColumn fun i => (a.entry i : H →L[ℂ] H)) := by
  change rectangle (fun i k => (step j a f (B i k)).toCLM) =
    (rectangle fun i k => (f (inputBlock j a B i k)).toCLM).comp
      (diagonalColumn fun i => (a.entry i : H →L[ℂ] H))
  apply ContinuousLinearMap.ext
  intro u
  ext i
  simp only [rectangle_apply, step_toCLM_apply, ContinuousLinearMap.comp_apply,
    sum_apply, mul_apply_eq_comp, Fintype.sum_prod_type_right,
    diagonalColumn_apply, inputBlock]

/-- The amplified output norm is bounded by the enlarged input test. -/
theorem norm_rectangularTest_step_le (a : FC) (B : Matrix m n N.toStarSubalgebra) (f : PW) :
    ‖(rectangularTest B (step j a f)).toCLM‖ ≤ ‖(rectangularTest (inputBlock j a B) f).toCLM‖ := by
  let ρ := M.toStarSubalgebra.subtype
  have hnorm := norm_diagonalColumn_le_one (n := n) (fun i => ρ (a.entry i)) (normalized_map ρ a)
  have hcol : ‖diagonalColumn (n := n) (fun i => (a.entry i : H →L[ℂ] H))‖ ≤ 1 := hnorm
  rw [rectangularTest_step_factor]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left hcol (norm_nonneg _)).trans_eq (mul_one _)

/-- Every normalized finite right column preserves the genuine concrete
rectangular CB bound, so no contractivity hypothesis is required for the orbit. -/
theorem preservesRectangularBound : PreservesRectangularBound j := by
  intro a C f hf m n B
  have h1 := norm_rectangularTest_step_le j a B f
  have h2 := rectangularBound_of_finite hf.2 (inputBlock j a B)
  have h3 := norm_inputBlock_le j a B
  refine h1.trans (h2.trans ?_)
  by_cases hC : 0 ≤ C
  · exact mul_le_mul_of_nonneg_left h3 hC
  · have hB : ‖rectangle (fun i k => (B i k : G →L[ℂ] G))‖ = 0 := by
      apply le_antisymm _ (rectangle (fun i k => (B i k : G →L[ℂ] G))).opNorm_nonneg
      by_contra! hp
      exact (not_lt_of_ge (((rectangularTest B f).toCLM).opNorm_nonneg.trans (hf.2 m n B)))
        (mul_neg_of_neg_of_pos (lt_of_not_ge hC) hp)
    have hExt : ‖rectangle (fun i k => (inputBlock j a B i k : G →L[ℂ] G))‖ = 0 :=
      le_antisymm (h3.trans_eq hB)
        (rectangle (fun i k => (inputBlock j a B i k : G →L[ℂ] G))).opNorm_nonneg
    rw [hExt, hB]

/-- The original common-column closed orbit is compact without any
additional norm-preservation assumption. -/
theorem isCompact_closed_familyOrbit {τ : Type*}
    (C : τ → ℝ) (f : τ → PW) (hf : ∀ t, f t ∈ rectangularBall N M (C t)) :
    IsCompact (closure (familyOrbit j f)) :=
  ColumnOrbit.isCompact_closure_familyOrbit j (preservesRectangularBound j) C f hf

/-- The original common-column orbit contains a compact minimal
invariant set in its closure, unconditionally on the column estimate. -/
theorem exists_minimal_familyOrbit {τ : Type*}
    (C : τ → ℝ) (f : τ → PW) (hf : ∀ t, f t ∈ rectangularBall N M (C t)) :
    ∃ K ⊆ closure (familyOrbit j f), IsCompact K ∧
      MinimalOrbit.IsMinimalInvariant (familyStep j) K :=
  ColumnOrbit.exists_minimal_closed_familyOrbit j (preservesRectangularBound j) C f hf

end Concrete

end ExpectationGap.ColumnRectangularBound
