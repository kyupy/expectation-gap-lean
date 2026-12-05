import ColumnLocalization
import ColumnResidualWOT

/-! The finite-block estimate in the forward localization argument:
the localized leading term is bounded by the localized supremum test,
and the coefficient of the residual is uniformly bounded. -/

open scoped BigOperators Matrix InnerProductSpace InnerProduct CStarAlgebra
open ContinuousLinearMap

namespace ExpectationGap.LocalizedColumnBound
open ExpectationGap.ColumnAveraging ExpectationGap.ColumnResidualWOT
open ExpectationGap.RectangularObservation

variable {P H : Type*} [CStarAlgebra P] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Represent a coefficient matrix on finite Hilbert sums. -/
noncomputable def represented {m n : Type*} [Fintype n]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n P) :
    (PiLp 2 fun _ : n => H) →L[ℂ] (PiLp 2 fun _ : m => H) :=
  rectangle fun i j => ρ (X i j)

@[simp] theorem represented_apply {m n : Type*} [Fintype n]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n P)
    (x : PiLp 2 fun _ : n => H) (i : m) : represented ρ X x i = ∑ j, ρ (X i j) (x j) :=
  rectangle_apply _ _ _

theorem represented_mul {m n l : Type*} [Fintype n] [Fintype l]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (A : Matrix m n P) (B : Matrix n l P) :
    represented ρ (A * B) = (represented ρ A).comp (represented ρ B) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.ext_iff 2).mpr
  funext i
  change represented ρ (A * B) x i = represented ρ A (represented ρ B x) i
  simp only [represented_apply, Matrix.mul_apply, map_sum, map_mul, sum_apply,
    mul_apply_eq_comp]
  exact Finset.sum_comm

theorem represented_add {m n : Type*} [Fintype m] [Fintype n]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (A B : Matrix m n P) :
    represented ρ (A + B) = represented ρ A + represented ρ B := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.ext_iff 2).mpr
  funext i
  change represented ρ (A + B) x i = represented ρ A x i + represented ρ B x i
  simp only [represented_apply, Matrix.add_apply, map_add, add_apply, Finset.sum_add_distrib]

theorem represented_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (X : Matrix m n P) :
    represented ρ X.conjTranspose = (represented ρ X).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, represented_apply, Matrix.conjTranspose_apply,
    map_star, ContinuousLinearMap.star_eq_adjoint, sum_inner, inner_sum,
    ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

theorem represented_scalarDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (p : P) :
    represented ρ (scalarDiagonal n p) = hilbertDiagonal (ρ p) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.ext_iff 2).mpr
  funext i
  change represented ρ (scalarDiagonal n p) x i = hilbertDiagonal (ρ p) x i
  rw [represented_apply, hilbertDiagonal_apply]
  simp only [scalarDiagonal, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The diagonal of a star projection is a genuine Hilbert-space projection. -/
theorem hilbertDiagonal_projection {n : Type*} [Fintype n] [DecidableEq n]
    {a : H →L[ℂ] H} (ha : IsStarProjection a) :
    IsStarProjection (hilbertDiagonal (J := n) a) := by
  rw [isStarProjection_iff']
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    apply (WithLp.ext_iff 2).mpr
    funext i
    change hilbertDiagonal a (hilbertDiagonal a x) i = hilbertDiagonal a x i
    simp only [hilbertDiagonal_apply]
    exact DFunLike.congr_fun ha.isIdempotentElem.eq (x i)
  · rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [PiLp.inner_apply, hilbertDiagonal_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [ha.isSelfAdjoint.adjoint_eq] using a.adjoint_inner_left (y i) (x i)

/-- Orthogonal scalar diagonals have operator norm at most one. -/
theorem norm_hilbertDiagonal_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {a : H →L[ℂ] H} (ha : IsStarProjection a) : ‖hilbertDiagonal (J := n) a‖ ≤ 1 :=
  IsStarProjection.norm_le _ (hilbertDiagonal_projection ha)

section FiniteBlock

variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
  [DecidableEq n]

/-- The truncated column is contractive when its initial-support sum is
a projection. Its Gram is the truncated support, not the full carrier. -/
theorem norm_represented_blockCol_le (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : ι → P) (hs : IsStarProjection (initialSum v)) :
    ‖represented ρ (blockCol (n := n) v)‖ ≤ 1 := by
  let V := represented ρ (blockCol (n := n) v)
  have hV : V.adjoint.comp V = hilbertDiagonal (ρ (initialSum v)) := by
    change (represented ρ (blockCol (n := n) v)).adjoint.comp (represented ρ (blockCol (n := n) v)) = _
    rw [← represented_conjTranspose, ← represented_mul, blockCol_gram, represented_scalarDiagonal]
  change ‖V‖ ≤ 1
  apply (sq_le_sq₀ (norm_nonneg V) zero_le_one).mp
  rw [one_pow, pow_two, ← V.norm_adjoint_comp_self, hV]
  exact norm_hilbertDiagonal_le_one (hs.map ρ)

/-- Multiplying by the represented column adjoint cannot increase the
norm of the input rectangular block. -/
theorem norm_represented_blockRow_le (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : ι → P) (hs : IsStarProjection (initialSum v)) (X : Matrix m n P) :
    ‖represented ρ (blockRow v X)‖ ≤ ‖represented ρ X‖ := by
  rw [blockRow_eq_mul_conjTranspose, represented_mul, represented_conjTranspose]
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_left (norm_represented_blockCol_le ρ v hs) (norm_nonneg _)).trans
    (mul_one _).le

variable [DecidableEq ι]

/-- The leading term is bounded by the localized G test. The residual
left factor is bounded by the rectangular map cap on the same input size. -/
theorem finite_localized_factor_bounds (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P)
    (v : ι → P) (p : P) (hp : IsStarProjection p)
    (hvp : ∀ i, p * v i = v i) (hs : IsStarProjection (initialSum v))
    (X : Matrix m n P) (hX : ‖represented ρ X‖ ≤ 1) {C G : ℝ}
    (hC : 0 ≤ C)
    (hS : ∀ Y : Matrix m n P, ‖represented ρ (Y.map S)‖ ≤ C * ‖represented ρ Y‖)
    (hG : ∀ Y : Matrix m (ι × n) P, ‖represented ρ Y‖ ≤ 1 →
      ‖represented ρ (((Y * scalarDiagonal (ι × n) p).map S) *
        scalarDiagonal (ι × n) p)‖ ≤ G) :
    ‖represented ρ (((blockRow v X).map S * scalarDiagonal (ι × n) p) * blockCol v)‖ ≤ G ∧
      ‖represented ρ ((X * scalarDiagonal n (residual v)).map S)‖ ≤ C := by
  constructor
  · have htest := hG (blockRow v X) ((norm_represented_blockRow_le ρ v hs X).trans hX)
    rw [blockRow_mul_carrier v p hvp hp.isSelfAdjoint.star_eq] at htest
    rw [represented_mul]
    refine (opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (norm_represented_blockCol_le ρ v hs) (norm_nonneg _)).trans
      (by simpa only [mul_one] using htest)
  · have hq := isStarProjection_residual hs
    refine (hS _).trans ?_
    have hXq : ‖represented ρ (X * scalarDiagonal n (residual v))‖ ≤ 1 := by
      rw [represented_mul, represented_scalarDiagonal]
      refine (opNorm_comp_le _ _).trans ?_
      have hd := norm_hilbertDiagonal_le_one (n := n) (hq.map ρ)
      exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (by simpa only [mul_one] using hX)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hXq hC

end FiniteBlock
section ClusterLimit
open Filter
open scoped Topology

variable {m n Λ : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Exact operator factorization after representation. The first factor
in the residual is separate from the strongly vanishing final diagonal. -/
theorem finite_localized_operator_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P) (v : ι → P) (p z : P)
    (hp : ∀ i, p * v i = v i) (hz : ∀ i, v i * z = v i)
    (hs : IsStarProjection (initialSum v)) (X : Matrix m n P) :
    represented ρ (X.map (entryAverage S (residualColumn v)) * scalarDiagonal n z) =
      represented ρ (((blockRow v X).map S * scalarDiagonal (ι × n) p) * blockCol v) +
        (represented ρ ((X * scalarDiagonal n (residual v)).map S)).comp
          (hilbertDiagonal (ρ (residual v * z))) := by
  rw [evaluation_localized_factorization S v p z hp hz (isStarProjection_residual hs) X,
    represented_add]
  congr 1
  rw [represented_mul, represented_scalarDiagonal]

/-- Apply the forward localization estimate at an actual WOT cluster
filter, for one arbitrary rectangular contraction. The weak limit is of
the full averages, not of the residual-free factors by assumption.
The only topological hypothesis on the residual is the strong vanishing
proved for central-support exhaustion in CentralSupportSOT. -/
theorem localized_test_bound_of_cluster
    {κ : Λ → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    {l : Filter Λ} [NeBot l]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P) (v : ∀ k, κ k → P)
    (p z : P) (hp : IsStarProjection p) (hvp : ∀ k i, p * v k i = v k i)
    (hvz : ∀ k i, v k i * z = v k i) (hs : ∀ k, IsStarProjection (initialSum (v k)))
    (X : Matrix m n P) (hX : ‖represented ρ X‖ ≤ 1) {C G : ℝ} (hC : 0 ≤ C)
    (hS : ∀ Y : Matrix m n P, ‖represented ρ (Y.map S)‖ ≤ C * ‖represented ρ Y‖)
    (hG : ∀ k (Y : Matrix m (κ k × n) P), ‖represented ρ Y‖ ≤ 1 →
      ‖represented ρ (((Y * scalarDiagonal (κ k × n) p).map S) *
        scalarDiagonal (κ k × n) p)‖ ≤ G)
    (hzero : ∀ x : PiLp 2 fun _ : n => H, Tendsto
      (fun k => hilbertDiagonal (ρ (residual (v k) * z)) x) l (𝓝 0))
    {Q : (PiLp 2 fun _ : n => H) →WOT[ℂ] (PiLp 2 fun _ : m => H)}
    (hQ : Tendsto (fun k => ContinuousLinearMapWOT.ofCLM (represented ρ
      (X.map (entryAverage S (residualColumn (v k))) * scalarDiagonal n z))) l (𝓝 Q)) :
    ‖Q.toCLM‖ ≤ G := by
  let A (k : Λ) := represented ρ ((X * scalarDiagonal n (residual (v k))).map S)
  let B (k : Λ) := hilbertDiagonal (J := n) (ρ (residual (v k) * z))
  have hF (k : Λ) := finite_localized_factor_bounds ρ S (v k) p hp (hvp k) (hs k)
    X hX hC hS (hG k)
  have hR := tendsto_wot_comp_zero A B (Eventually.of_forall fun k => (hF k).2) hzero
  refine opNorm_le_of_wot_residual hQ hR (Eventually.of_forall fun k => ?_)
  rw [ContinuousLinearMapWOT.toCLM_sub]
  change ‖represented ρ (X.map (entryAverage S (residualColumn (v k))) *
      scalarDiagonal n z) - (A k).comp (B k)‖ ≤ G
  rw [finite_localized_operator_factorization ρ S (v k) p z (hvp k) (hvz k) (hs k)]
  change ‖represented ρ (((blockRow (v k) X).map S * scalarDiagonal (κ k × n) p) *
    blockCol (v k)) + (A k).comp (B k) - (A k).comp (B k)‖ ≤ G
  rw [add_sub_cancel_right]
  exact (hF k).1

end ClusterLimit

end ExpectationGap.LocalizedColumnBound
