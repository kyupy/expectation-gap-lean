import LocalizedColumnBound
import NormalAveragingRowBound

/-! Concrete finite synthesis/analysis transports for the properly infinite
extraction. Rectangles may have independently indexed rows and columns.
The square floor is preserved by the original corner transport, not by
the independent signed-entry extraction. -/

open ContinuousLinearMap
open scoped Classical Topology BigOperators Matrix InnerProductSpace CStarAlgebra

set_option maxHeartbeats 900000

namespace ExpectationGap.IsometryMatrixTransport
open NormalAveragingRowBound RectangularObservation

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "Op" => H →L[ℂ] H

/-- The exact synthesis and analysis of an orthogonal family of isometries,
including an empty family. -/
theorem row_gram {I : Type*} [Fintype I] (v : I → Op)
    (h : ∀ i j, star (v i) * v j = if i = j then 1 else 0) :
    (row v).adjoint.comp (row v) = 1 := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.ext_iff 2).mpr
  funext i
  change ((row v).adjoint (row v x)) i = x i
  rw [adjoint_row, column_apply, row_apply, map_sum]
  have he (j : I) : star (v i) (v j (x j)) = if i = j then x j else 0 := by
    have hj := DFunLike.congr_fun (h i j) (x j)
    change star (v i) (v j (x j)) = ((if i = j then 1 else 0) : Op) (x j) at hj
    by_cases hij : i = j <;> simpa [hij] using hj
  simp [he]

/-- Uniform norm cap without a nonemptiness assumption on the Hilbert space. -/
theorem synthesis_norm_le_one (U : E →L[ℂ] H) (hU : U.adjoint.comp U = 1) : ‖U‖ ≤ 1 := by
  refine U.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  exact le_of_eq ((U.norm_map_iff_adjoint_comp_self).mpr hU x)

/-- Independently indexed isometric rows give a contractive rectangular
embedding and a contractive rectangular compression on genuine operators. -/
theorem rectangular_transport (U : E →L[ℂ] H) (V : F →L[ℂ] H)
    (hU : U.adjoint.comp U = 1) (hV : V.adjoint.comp V = 1) (X : F →L[ℂ] E) (Y : Op) :
    ‖U.comp (X.comp V.adjoint)‖ ≤ ‖X‖ ∧
    ‖U.adjoint.comp (Y.comp V)‖ ≤ ‖Y‖ := by
  have hu := synthesis_norm_le_one U hU
  have hv := synthesis_norm_le_one V hV
  have hu' : ‖U.adjoint‖ ≤ 1 := by
    rw [show ‖U.adjoint‖ = ‖U‖ from LinearIsometryEquiv.norm_map _ _]
    exact hu
  have hv' : ‖V.adjoint‖ ≤ 1 := by
    rw [show ‖V.adjoint‖ = ‖V‖ from LinearIsometryEquiv.norm_map _ _]
    exact hv
  constructor
  · have hinner : ‖X.comp V.adjoint‖ ≤ ‖X‖ :=
      (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hv' (norm_nonneg X)).trans_eq (mul_one _))
    exact (opNorm_comp_le _ _).trans <|
      (mul_le_mul hu hinner (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hinner : ‖Y.comp V‖ ≤ ‖Y‖ :=
      (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg Y)).trans_eq (mul_one _))
    exact (opNorm_comp_le _ _).trans <|
      (mul_le_mul hu' hinner (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem conj_mono (U : E →L[ℂ] H) {X Y : E →L[ℂ] E} (h : X ≤ Y) :
    U.comp (X.comp U.adjoint) ≤ U.comp (Y.comp U.adjoint) := by
  rw [← sub_nonneg]
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).conj_adjoint U
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (by simpa only [sub_comp, comp_sub] using hp)

private theorem gram_range_le_one (U : E →L[ℂ] H) (hU : U.adjoint.comp U = 1) :
    U.comp U.adjoint ≤ 1 := by
  have hn : ‖U.adjoint‖ ≤ 1 := by
    rw [show ‖U.adjoint‖ = ‖U‖ from LinearIsometryEquiv.norm_map _ _]
    exact synthesis_norm_le_one U hU
  have hp := (norm_map_le_norm_iff_le U.adjoint).mp fun x =>
    ((U.adjoint).le_opNorm x).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg x)).trans_eq (one_mul _))
  simpa only [adjoint_adjoint, one_def] using hp

/-- A finite isometric embedding is generally nonunital; it still sends a
square effect to an ambient effect. -/
theorem square_embedding_effect (U : E →L[ℂ] H) (hU : U.adjoint.comp U = 1)
    (X : E →L[ℂ] E) (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) :
    0 ≤ U.comp (X.comp U.adjoint) ∧ U.comp (X.comp U.adjoint) ≤ 1 := by
  constructor
  · simpa only [zero_comp, comp_zero] using conj_mono U hX₀
  · exact (conj_mono U hX₁).trans (by
      simpa only [one_def, id_comp] using gram_range_le_one U hU)

private theorem adjoint_conj_conj (U : E →L[ℂ] H) (hU : U.adjoint.comp U = 1)
    (X : E →L[ℂ] E) :
    U.adjoint.comp ((U.comp (X.comp U.adjoint)).comp U) = X := by
  calc
    _ = (U.adjoint.comp U).comp (X.comp (U.adjoint.comp U)) := by
      simp only [comp_assoc]
    _ = X := by simp only [hU, one_def, id_comp, comp_id]

/-- A lower floor at the embedded effect pulls back along an isometric
synthesis map with the *same* δ, because compression of the ambient unit
is exactly the smaller unit. This does not use positivity of the map Y↦Z. -/
theorem square_floor_pullback (U : E →L[ℂ] H) (hU : U.adjoint.comp U = 1)
    (X : E →L[ℂ] E) (Z : Op) (δ : ℝ)
    (hZ : U.comp (X.comp U.adjoint) - (δ : ℂ) • 1 ≤ Z) :
    X - (δ : ℂ) • 1 ≤ U.adjoint.comp (Z.comp U) := by
  have h := conj_mono U.adjoint hZ
  rw [adjoint_adjoint, sub_comp, comp_sub, smul_comp, comp_smul, adjoint_conj_conj U hU] at h
  have hunit : U.adjoint.comp ((1 : Op).comp U) = 1 := by
    rw [one_def, id_comp, hU]
  rw [hunit] at h
  exact h


section AlgebraEntries

variable (A : StarSubalgebra ℂ (H →L[ℂ] H))
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Synthesis inside the unital ambient star algebra, without asserting
that this finite corner contains the ambient identity. -/
noncomputable def embedEntries (u : m → A) (v : n → A) (X : Matrix m n A) : A :=
  ∑ i, ∑ j, u i * X i j * star (v j)

/-- Analysis inside the same star algebra. -/
noncomputable def cutEntries (u : m → A) (v : n → A) (Y : A) : Matrix m n A :=
  fun i j => star (u i) * Y * v j

/-- Concrete realization of an algebra-valued rectangle. -/
noncomputable def block (X : Matrix m n A) :
    (PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : m => H) :=
  rectangle (fun i j => (X i j : Op))

/-- Realization commutes with the finite double-sum synthesis. -/
theorem embedEntries_eq (u : m → A) (v : n → A) (X : Matrix m n A) :
    (embedEntries A u v X : Op) =
      (row fun i => (u i : Op)).comp
        ((block A X).comp (row fun j => (v j : Op)).adjoint) := by
  apply ContinuousLinearMap.ext
  intro x
  change A.subtype (∑ i, ∑ j, u i * X i j * star (v j)) x = _
  simp only [map_sum, map_mul, map_star, sum_apply, mul_apply_eq_comp, comp_apply,
    row_apply, block, rectangle_apply, adjoint_row, column_apply]
  rfl

/-- Realization commutes with the rectangular coefficient compression. -/
theorem cutEntries_eq (u : m → A) (v : n → A) (Y : A) :
    block A (cutEntries A u v Y) = (row fun i => (u i : Op)).adjoint.comp
      ((Y : Op).comp (row fun j => (v j : Op))) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.ext_iff 2).mpr
  funext i
  simp only [block, cutEntries, rectangle_apply, comp_apply, adjoint_row, column_apply, row_apply]
  change (∑ j, A.subtype (star (u i) * Y * v j) (x j)) = _
  simp only [map_mul, map_star, mul_apply_eq_comp, map_sum]
  rfl

/-- Use different finite row and column selections. The indices may be
empty, and both caps remain valid in that case. -/
theorem rectangular_entries_cap (u : m → A) (v : n → A) (X : Matrix m n A) (Y : A)
    (hu : ∀ i j, star (u i : Op) * (u j : Op) = if i = j then 1 else 0)
    (hv : ∀ i j, star (v i : Op) * (v j : Op) = if i = j then 1 else 0) :
    ‖(embedEntries A u v X : Op)‖ ≤ ‖block A X‖ ∧
    ‖block A (cutEntries A u v Y)‖ ≤ ‖(Y : Op)‖ := by
  rw [embedEntries_eq, cutEntries_eq]
  exact rectangular_transport _ _ (row_gram _ hu) (row_gram _ hv) _ _

/-- A square effect in the finite matrix corner is an effect in the
original algebra, even though the corner embedding is not unital. -/
theorem square_entries_effect (u : m → A) (X : Matrix m m A)
    (hu : ∀ i j, star (u i : Op) * (u j : Op) = if i = j then 1 else 0)
    (h₀ : 0 ≤ block A X) (h₁ : block A X ≤ 1) :
    0 ≤ (embedEntries A u u X : Op) ∧ (embedEntries A u u X : Op) ≤ 1 := by
  rw [embedEntries_eq]
  exact square_embedding_effect _ (row_gram _ hu) _ h₀ h₁

/-- The precise floor comparison used before the separate cube-root
conjugation step. The algebra-valued output ranges need not coincide. -/
theorem square_entries_floor (B : StarSubalgebra ℂ Op)
    (u : m → A) (v : m → B) (hev : ∀ i, (u i : Op) = (v i : Op))
    (X : Matrix m m A) (Y : B) (δ : ℝ)
    (hu : ∀ i j, star (u i : Op) * (u j : Op) = if i = j then 1 else 0)
    (hy : (embedEntries A u u X : Op) - (δ : ℂ) • 1 ≤ (Y : Op)) :
    block A X - (δ : ℂ) • 1 ≤ block B (cutEntries B v v Y) := by
  rw [embedEntries_eq] at hy
  rw [cutEntries_eq]
  have he : (fun i => (v i : Op)) = fun i => (u i : Op) := funext fun i => (hev i).symm
  rw [he]
  exact square_floor_pullback _ (row_gram _ hu) _ _ _ hy

end AlgebraEntries


section CornerMap

variable (A B : StarSubalgebra ℂ (H →L[ℂ] H)) {m n : Type*} [Fintype m] [Fintype n]

/-- The original finite corner map of a bounded map between concrete
algebras has the original rectangular budget. All row and column
selections are kept separate. -/
theorem cornerMap_rectangular_cap (T : A →L[ℂ] B)
    (uA : m → A) (vA : n → A) (uB : m → B) (vB : n → B) (X : Matrix m n A)
    (hU : ∀ i, (uA i : Op) = (uB i : Op)) (hV : ∀ j, (vA j : Op) = (vB j : Op))
    (hu : ∀ i j, star (uA i : Op) * (uA j : Op) = if i = j then 1 else 0)
    (hv : ∀ i j, star (vA i : Op) * (vA j : Op) = if i = j then 1 else 0) :
    ‖block B (cutEntries B uB vB (T (embedEntries A uA vA X)))‖ ≤ ‖T‖ * ‖block A X‖ := by
  let Y := embedEntries A uA vA X
  have huB (i j : m) : star (uB i : Op) * (uB j : Op) = if i = j then 1 else 0 := by
    rw [← hU i, ← hU j, hu]
  have hvB (i j : n) : star (vB i : Op) * (vB j : Op) = if i = j then 1 else 0 := by
    rw [← hV i, ← hV j, hv]
  have hY : ‖Y‖ ≤ ‖block A X‖ := (rectangular_entries_cap A uA vA X 0 hu hv).1
  have hcut : ‖block B (cutEntries B uB vB (T Y))‖ ≤ ‖T Y‖ :=
    (rectangular_entries_cap B uB vB 0 (T Y) huB hvB).2
  exact hcut.trans ((T.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg T)))

/-- An effect floor on the included algebra transfers to the original
square corner map. It does not transfer merely by independent signs. -/
theorem cornerMap_square_floor (hBA : B ≤ A) (T : A →L[ℂ] B) (δ : ℝ)
    (hT : ∀ a : B, 0 ≤ (a : Op) → (a : Op) ≤ 1 →
      (a : Op) - (δ : ℂ) • 1 ≤ (T (StarSubalgebra.inclusion hBA a) : Op))
    (u : m → B) (X : Matrix m m B)
    (hu : ∀ i j, star (u i : Op) * (u j : Op) = if i = j then 1 else 0)
    (h₀ : 0 ≤ block B X) (h₁ : block B X ≤ 1) :
    block B X - (δ : ℂ) • 1 ≤
      block B (cutEntries B u u (T (StarSubalgebra.inclusion hBA (embedEntries B u u X)))) := by
  have he := square_entries_effect B u X hu h₀ h₁
  exact square_entries_floor B B u u (fun _ => rfl) X
    (T (StarSubalgebra.inclusion hBA (embedEntries B u u X))) δ hu
    (hT _ he.1 he.2)

end CornerMap


section InfiniteFamily

variable {R : Type*} [Semiring R] [StarRing R]

private theorem star_pow_mul_pow_eq_one (u : R) (hu : star u * u = 1) (i : ℕ) :
    star (u ^ i) * u ^ i = 1 := by
  induction i with
  | zero => simp
  | succ i hi =>
    simp only [pow_succ, star_mul]
    calc
      _ = star u * (star (u ^ i) * u ^ i) * u := by simp only [mul_assoc]
      _ = 1 := by rw [hi, mul_one, hu]

/-- Two isometries of orthogonal range yield countably many without
requiring their ranges to exhaust the identity. -/
theorem exists_countable_isometries (u v : R)
    (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    ∃ w : ℕ → R, ∀ i j, star (w i) * w j = if i = j then 1 else 0 := by
  let w (i : ℕ) := u ^ i * v
  have hdiag (i : ℕ) : star (w i) * w i = 1 := by
    calc
      _ = star v * (star (u ^ i) * u ^ i) * v := by simp only [w, star_mul, mul_assoc]
      _ = 1 := by rw [star_pow_mul_pow_eq_one u hu, mul_one, hv]
  have hlt (i j : ℕ) (hij : i < j) : star (w i) * w j = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hpow : u ^ (i + k + 1) = u ^ i * (u * u ^ k) := by
      rw [show i + k + 1 = i + (k + 1) by omega, pow_add, pow_succ']
    calc
      _ = star v * (star (u ^ i) * u ^ i) * u * u ^ k * v := by
        simp only [w, star_mul, hpow, mul_assoc]
      _ = 0 := by rw [star_pow_mul_pow_eq_one u hu, mul_one, hvu, zero_mul, zero_mul]
  refine ⟨w, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [h.ne] using hlt i j h
  · simpa using hdiag i
  · simpa [h.ne.symm, star_mul, star_zero] using congrArg star (hlt j i h)

end InfiniteFamily


end ExpectationGap.IsometryMatrixTransport
