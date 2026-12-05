import SignedMatrixExtraction
import IsometryMatrixTransport
import Mathlib.Analysis.CStarAlgebra.Hom
import SpectralEffectDensity

/-! Identify the genuine abstract C⋆-matrix norm with each faithful concrete
Hilbert-space rectangular realization. This connects independent-sign
extraction to the original operator-algebra corner cap. -/

open ContinuousLinearMap CStarMatrix
open scoped Classical Matrix BigOperators InnerProductSpace

set_option maxHeartbeats 900000

namespace ExpectationGap.SignedConcreteTransport
open LocalizedColumnBound

section RectangularNorm

open scoped WithCStarModule
open WithCStarModule CStarModule

variable {m n l P : Type*} [Fintype m] [Fintype n] [Fintype l]
  [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]

omit [Fintype l] [PartialOrder P] [StarOrderedRing P] in
private theorem rect_toCLM_mul (X : CStarMatrix m n P) (Y : CStarMatrix n l P) :
    toCLM (X * Y : CStarMatrix m l P) = (toCLM Y).comp (toCLM X) := by
  ext v j
  simp only [toCLM_apply_eq_sum, ContinuousLinearMap.comp_apply, equiv_symm_pi_apply,
    CStarMatrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem rect_mul_le (X : CStarMatrix m n P) (Y : CStarMatrix n l P) :
    ‖(X * Y : CStarMatrix m l P)‖ ≤ ‖X‖ * ‖Y‖ := by
  simp only [CStarMatrix.norm_def, rect_toCLM_mul]
  rw [mul_comm]
  exact opNorm_comp_le _ _

private theorem rect_sq_le_gram (X : CStarMatrix m n P) :
    ‖X‖ ^ 2 ≤ ‖(X * X.conjTranspose : CStarMatrix m m P)‖ := by
  let G : CStarMatrix m m P := X * X.conjTranspose
  have h : ‖X‖ ≤ Real.sqrt ‖G‖ := by
    change ‖toCLM X‖ ≤ Real.sqrt ‖G‖
    refine (toCLM X).opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (norm_nonneg G), CStarModule.norm_sq_eq (A := P),
      ← inner_toCLM_conjTranspose_right]
    change ‖⟪v, ((toCLM X.conjTranspose).comp (toCLM X)) v⟫_P‖ ≤ ‖G‖ * ‖v‖ ^ 2
    rw [← rect_toCLM_mul]
    change ‖⟪v, (toCLM G) v⟫_P‖ ≤ ‖G‖ * ‖v‖ ^ 2
    calc
      _ ≤ ‖v‖ * ‖(toCLM G) v‖ := norm_inner_le _
      _ ≤ ‖v‖ * (‖G‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((toCLM G).le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have hh := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h
  rw [Real.sq_sqrt (norm_nonneg G)] at hh
  exact hh

private theorem rect_norm_le_conjTranspose (Y : CStarMatrix m n P) :
    ‖Y‖ ≤ ‖Y.conjTranspose‖ := by
  by_cases hy : ‖Y‖ = 0
  · rw [hy]; exact norm_nonneg _
  · have hp : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have h := (rect_sq_le_gram Y).trans (rect_mul_le Y Y.conjTranspose)
    rw [pow_two] at h
    exact le_of_mul_le_mul_left h hp

private theorem rect_norm_conjTranspose (X : CStarMatrix m n P) : ‖X.conjTranspose‖ = ‖X‖ := by
  have hXX : X.conjTranspose.conjTranspose = X := by
    ext i j; simp
  apply le_antisymm _ (rect_norm_le_conjTranspose X)
  simpa only [hXX] using rect_norm_le_conjTranspose X.conjTranspose

private theorem rect_sq_gram (X : CStarMatrix m n P) :
    ‖X‖ ^ 2 = ‖(X * X.conjTranspose : CStarMatrix m m P)‖ := by
  apply le_antisymm (rect_sq_le_gram X)
  simpa only [rect_norm_conjTranspose, pow_two] using rect_mul_le X X.conjTranspose

end RectangularNorm


section FaithfulRealization

variable {H P m n : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P] [Fintype m] [Fintype n]

private noncomputable def squareRep (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix n n P →⋆ₙₐ[ℂ] ((PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : n => H)) where
  toFun X := represented ρ (ofMatrix.symm X)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply (WithLp.ext_iff 2).mpr
    funext i
    simp [represented_apply]
  map_add' X Y := represented_add ρ (ofMatrix.symm X) (ofMatrix.symm Y)
  map_mul' X Y := represented_mul ρ (ofMatrix.symm X) (ofMatrix.symm Y)
  map_star' X := represented_conjTranspose ρ (ofMatrix.symm X)
  map_smul' z X := by
    apply ContinuousLinearMap.ext
    intro x
    apply (WithLp.ext_iff 2).mpr
    funext i
    simp [represented_apply, Finset.smul_sum]

omit [PartialOrder P] [StarOrderedRing P] [Fintype m] in
private theorem represented_single (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n P)
    (i : m) (j : n) (x : H) :
    represented ρ X (WithLp.toLp 2 (Pi.single j x)) i = ρ (X i j) x := by
  rw [represented_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    let u : n → H := Pi.single j x
    have hh : u k = 0 := by simp [u, hk]
    change ρ (X i k) (u k) = 0
    exact (congrArg (fun y => ρ (X i k) y) hh).trans (map_zero _)
  · simp

omit [PartialOrder P] [StarOrderedRing P] in
private theorem squareRep_injective (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hinj : Function.Injective ρ) :
    Function.Injective (squareRep (n := n) ρ) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply hinj
  apply ContinuousLinearMap.ext
  intro x
  have hh := congrArg (fun T : (PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : n => H) =>
    T (WithLp.toLp 2 (Pi.single j x)) i) h
  change represented ρ (ofMatrix.symm X) (WithLp.toLp 2 (Pi.single j x)) i =
    represented ρ (ofMatrix.symm Y) (WithLp.toLp 2 (Pi.single j x)) i at hh
  rw [represented_single, represented_single] at hh
  exact hh

/-- The true norm of a concrete finite rectangle under a faithful
representation. No square-padding loss and no nonemptiness premise. -/
theorem norm_represented_eq_cstarMatrix (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hinj : Function.Injective ρ)
    (X : CStarMatrix m n P) : ‖represented ρ (ofMatrix.symm X)‖ = ‖X‖ := by
  let Y : CStarMatrix m m P := X * X.conjTranspose
  let S := represented ρ (ofMatrix.symm X)
  have he : squareRep ρ Y = S.comp S.adjoint := by
    change represented ρ (ofMatrix.symm X * (ofMatrix.symm X).conjTranspose) = _
    rw [represented_mul, represented_conjTranspose]
  apply (sq_eq_sq₀ (norm_nonneg S) (norm_nonneg X)).mp
  change ‖S‖ ^ 2 = ‖X‖ ^ 2
  rw [rect_sq_gram]
  change ‖S‖ ^ 2 = ‖Y‖
  have hnorm := NonUnitalStarAlgHom.norm_map (squareRep ρ) (squareRep_injective ρ hinj) Y
  rw [he] at hnorm
  calc
    ‖S‖ ^ 2 = ‖S.adjoint‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖S.adjoint.adjoint.comp S.adjoint‖ := (by simpa only [pow_two] using (norm_adjoint_comp_self S.adjoint).symm)
    _ = ‖Y‖ := by simpa only [adjoint_adjoint] using hnorm

end FaithfulRealization



open SignedMatrixExtraction

private theorem norm_entrywiseExtract_le_bound {m n A B : Type*} [Fintype m] [Fintype n]
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B]
    (Q : CStarMatrix m n A →L[ℂ] CStarMatrix m n B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X, ‖Q X‖ ≤ C * ‖X‖) (X : CStarMatrix m n A) :
    ‖entrywiseExtract Q X‖ ≤ C * ‖X‖ :=
  (norm_entrywiseExtract_le Q X).trans
    (mul_le_mul_of_nonneg_right (Q.opNorm_le_bound hC h) (norm_nonneg X))

section SignedCorners

open IsometryMatrixTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H) {m n : Type*} [Fintype m] [Fintype n]
attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H
local notation "MatA" => CStarMatrix m n A
local notation "MatP" => CStarMatrix m n P

private noncomputable def cornerLinear (T : A →L[ℂ] P)
    (uA : m → A) (vA : n → A) (uP : m → P) (vP : n → P) : MatA →ₗ[ℂ] MatP where
  toFun X := ofMatrix <| cutEntries P uP vP (T (embedEntries A uA vA (ofMatrix.symm X)))
  map_add' X Y := by
    ext i j
    simp [embedEntries, cutEntries, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [embedEntries, cutEntries, Finset.smul_sum]

private theorem embed_single (u : m → A) (v : n → A) (i : m) (j : n) (x : A) :
    embedEntries A u v (Matrix.single i j x) = u i * x * star (v j) := by
  unfold embedEntries
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · simp

private theorem norm_block_eq (B : VonNeumannAlgebra H) (X : CStarMatrix m n B.toStarSubalgebra) :
    ‖block B.toStarSubalgebra (ofMatrix.symm X)‖ = ‖X‖ :=
  norm_represented_eq_cstarMatrix B.toStarSubalgebra.subtype Subtype.val_injective X

set_option backward.isDefEq.respectTransparency false in
/-- The signed matching entry maps of the original bounded map satisfy the
genuine rectangular budget for arbitrary finite row and column selections.
No matrix-unit exhaustion and no complete boundedness of the input map
are needed. -/
theorem norm_entry_maps_corner_le (T : A →L[ℂ] P)
    (uA : m → A) (vA : n → A) (uP : m → P) (vP : n → P) (X : Matrix m n A)
    (hU : ∀ i, (uA i : Op) = (uP i : Op)) (hV : ∀ j, (vA j : Op) = (vP j : Op))
    (hu : ∀ i j, star (uA i : Op) * (uA j : Op) = if i = j then 1 else 0)
    (hv : ∀ i j, star (vA i : Op) * (vA j : Op) = if i = j then 1 else 0) :
    ‖block P (fun i j => star (uP i) * T (uA i * X i j * star (vA j)) * vP j)‖ ≤
      ‖T‖ * ‖block A X‖ := by
  let L := cornerLinear M N T uA vA uP vP
  have hL (Y : MatA) : ‖L Y‖ ≤ ‖T‖ * ‖Y‖ := by
    rw [← norm_block_eq M (L Y), ← norm_block_eq N Y]
    exact cornerMap_rectangular_cap A P T uA vA uP vP _ hU hV hu hv
  have hcont : Continuous (L : MatA → MatP) := by
    change Continuous (fun X : m → n → A => fun i j =>
      star (uP i) * T (embedEntries A uA vA (Matrix.of X)) * vP j)
    have hE : Continuous (fun X : m → n → A => embedEntries A uA vA (Matrix.of X)) := by
      unfold embedEntries
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      change Continuous (fun X : m → n → A => uA i * X i j * star (vA j))
      have hval : Continuous (fun X : m → n → A => X i j) :=
        continuous_apply_apply i j
      exact (continuous_const.mul hval).mul continuous_const
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_const.mul (T.continuous.comp hE)).mul continuous_const
  let Q : MatA →L[ℂ] MatP := ⟨L, hcont⟩
  let Y : MatA := ofMatrix X
  have hresult :
      entrywiseExtract Q Y = ofMatrix (fun i j =>
        star (uP i) * T (uA i * X i j * star (vA j)) * vP j) := by
    apply CStarMatrix.ext
    intro i j
    change (cutEntries P uP vP (T (embedEntries A uA vA (Matrix.single i j (X i j))))) i j = _
    rw [embed_single]
    rfl
  have hb := norm_entrywiseExtract_le_bound Q (norm_nonneg T) hL Y
  rw [hresult] at hb
  let Z : MatP := ofMatrix (fun i j =>
    star (uP i) * T (uA i * X i j * star (vA j)) * vP j)
  change ‖block P (ofMatrix.symm Z)‖ ≤ ‖T‖ * ‖block A (ofMatrix.symm Y)‖
  rw [norm_block_eq M, norm_block_eq N]
  exact hb

end SignedCorners


end ExpectationGap.SignedConcreteTransport
