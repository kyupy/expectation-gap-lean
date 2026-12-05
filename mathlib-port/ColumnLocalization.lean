import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Algebra of the finite partial-isometry localization in module averaging.

Write s = Σᵢ vᵢ* vᵢ, q = 1 − s, and let V be the rectangular column of
the diagonal blocks vᵢ. The finite truncation has V*V = D(s), not D(z)
unless it already exhausts z. It satisfies V D(z) = V and D(p) V = V.
Appending q gives an exactly normalized column, whose restriction to z
has Gram matrix D(z). No strong convergence or norm is asserted here. -/

open scoped BigOperators Matrix CStarAlgebra
namespace ExpectationGap.ColumnAveraging

variable {P : Type*} [CStarAlgebra P]

/-- The initial support is a projection, using the partial-isometry cubic identity. -/
theorem isStarProjection_initial {v : P} (hv : v * star v * v = v) :
    IsStarProjection (star v * v) := by
  rw [isStarProjection_iff']
  constructor
  · calc
      (star v * v) * (star v * v) = star v * (v * star v * v) := by simp only [mul_assoc]
      _ = star v * v := congrArg (star v * ·) hv
  · simp [star_mul]

theorem leftSupport_of_partialIsometry {v p : P} (hv : v * star v * v = v)
    (hp : p * (v * star v) = v * star v) : p * v = v := by
  calc
    p * v = p * ((v * star v) * v) := congrArg (p * ·) hv.symm
    _ = (p * (v * star v)) * v := (mul_assoc _ _ _).symm
    _ = v := by rw [hp, hv]

theorem rightSupport_of_partialIsometry {v z : P} (hv : v * star v * v = v)
    (hz : (star v * v) * z = star v * v) : v * z = v := by
  have he : v * (star v * v) = v := (mul_assoc _ _ _).symm.trans hv
  calc
    v * z = (v * (star v * v)) * z := congrArg (· * z) he.symm
    _ = v * ((star v * v) * z) := mul_assoc _ _ _
    _ = v := by rw [hz, he]

section ScalarColumn

variable {ι : Type*} [Fintype ι]

/-- Finite initial-support sum. -/
def initialSum (v : ι → P) : P := ∑ i, star (v i) * v i

/-- The residual of the ambient identity, not merely of the carrier z. -/
def residual (v : ι → P) : P := 1 - initialSum v

/-- Append the residual exactly once. -/
def residualColumn (v : ι → P) : (ι ⊕ Unit) → P :=
  Sum.elim v fun _ => residual v

theorem isStarProjection_initialSum (v : ι → P)
    (hv : ∀ i, v i * star (v i) * v i = v i)
    (horth : Pairwise fun i j => (star (v i) * v i) * (star (v j) * v j) = 0) :
    IsStarProjection (initialSum v) := by
  refine IsStarProjection.sum (s := Finset.univ) (f := fun i => star (v i) * v i)
    (fun i _ => isStarProjection_initial (hv i)) ?_
  intro i _ j _ hij
  exact ((isStarProjection_initial (hv i)).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
    (isStarProjection_initial (hv j)).isSelfAdjoint).mpr (horth hij)

theorem isStarProjection_residual {v : ι → P} (hs : IsStarProjection (initialSum v)) :
    IsStarProjection (residual v) := hs.one_sub

/-- Its restriction to z is z minus the truncated support. -/
theorem residual_mul_carrier (v : ι → P) (z : P)
    (hz : ∀ i, (star (v i) * v i) * z = star (v i) * v i) :
    residual v * z = z - initialSum v := by
  simp only [residual, sub_mul, one_mul, initialSum, Finset.sum_mul, hz]

/-- The extended column has squared column sum exactly one. -/
theorem residualColumn_normalized {v : ι → P} (hs : IsStarProjection (initialSum v)) :
    initialSum (residualColumn v) = 1 := by
  have hq := isStarProjection_residual hs
  unfold initialSum
  rw [Fintype.sum_sum_type]
  simp only [residualColumn, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  change initialSum v + (1 - initialSum v) = 1
  abel

/-- Entrywise column averaging, before requiring a bounded linear map. -/
def entryAverage (S : P → P) (a : ι → P) (x : P) : P :=
  ∑ i, S (x * star (a i)) * a i

theorem entryAverage_residualColumn (S : P → P) (v : ι → P) (x : P)
    (hq : IsStarProjection (residual v)) :
    entryAverage S (residualColumn v) x =
      entryAverage S v x + S (x * residual v) * residual v := by
  unfold entryAverage
  rw [Fintype.sum_sum_type]
  simp only [residualColumn, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    hq.isSelfAdjoint.star_eq]

end ScalarColumn

section Blocks

variable {m n ι : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The scalar diagonal D(z). -/
def scalarDiagonal (n : Type*) [DecidableEq n] (z : P) : Matrix n n P :=
  Matrix.diagonal fun _ => z

/-- The column V made of diagonal blocks D(vᵢ). -/
def blockCol (v : ι → P) : Matrix (ι × n) n P :=
  fun ij k => if ij.2 = k then v ij.1 else 0

/-- The row B of horizontal blocks X D(vᵢ*). -/
def blockRow (v : ι → P) (X : Matrix m n P) : Matrix m (ι × n) P :=
  fun i jk => X i jk.2 * star (v jk.1)

omit [Fintype ι] in
/-- The declared row is exactly X V*. -/
theorem blockRow_eq_mul_conjTranspose (v : ι → P) (X : Matrix m n P) :
    blockRow v X = X * (blockCol (n := n) v).conjTranspose := by
  ext i jk
  simp [blockRow, blockCol, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite]

/-- Evaluate the block row entrywise before multiplying by its column. -/
theorem evaluated_blockRow_mul_blockCol (S : P → P) (v : ι → P) (X : Matrix m n P) :
    (blockRow v X).map S * blockCol v = X.map (entryAverage S v) := by
  ext i k
  simp [blockRow, blockCol, Matrix.mul_apply, Fintype.sum_prod_type, entryAverage, mul_ite]

/-- The Gram matrix is D(s) for the truncated support s. -/
theorem blockCol_gram (v : ι → P) :
    (blockCol (n := n) v).conjTranspose * blockCol v =
      scalarDiagonal n (initialSum v) := by
  ext j k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    blockCol, scalarDiagonal, Matrix.diagonal_apply, initialSum]
  by_cases h : j = k
  · subst k
    simp [apply_ite, ite_mul]
  · simp [h, Ne.symm h]

omit [Fintype ι] in
theorem blockCol_mul_carrier (v : ι → P) (z : P) (hz : ∀ i, v i * z = v i) :
    blockCol (n := n) v * scalarDiagonal n z = blockCol v := by
  ext ij k
  simp [scalarDiagonal, blockCol, ite_mul, hz]

/-- Restrict the extended column to z to get Gram matrix D(z). -/
theorem residualBlockCol_restricted_gram {v : ι → P} (hs : IsStarProjection (initialSum v))
    {z : P} (hz : IsStarProjection z) :
    ((blockCol (n := n) (residualColumn v)) * scalarDiagonal n z).conjTranspose *
        ((blockCol (n := n) (residualColumn v)) * scalarDiagonal n z) =
      scalarDiagonal n z := by
  have hd : (scalarDiagonal n z).conjTranspose = scalarDiagonal n z := by
    simp [scalarDiagonal, Matrix.diagonal_conjTranspose, hz.isSelfAdjoint.star_eq]
  rw [Matrix.conjTranspose_mul, hd, Matrix.mul_assoc, ← Matrix.mul_assoc
      ((blockCol (n := n) (residualColumn v)).conjTranspose), blockCol_gram,
    residualColumn_normalized hs]
  simp [scalarDiagonal, hz.isIdempotentElem.eq]

variable [DecidableEq ι]

theorem carrier_mul_blockCol (v : ι → P) (p : P) (hp : ∀ i, p * v i = v i) :
    scalarDiagonal (ι × n) p * blockCol (n := n) v = blockCol v := by
  ext ij k
  simp [scalarDiagonal, blockCol, mul_ite, hp]

/-- The support assertion concerns the unevaluated block row B. -/
theorem blockRow_mul_carrier (v : ι → P) (p : P) (hp : ∀ i, p * v i = v i)
    (hpstar : star p = p) (X : Matrix m n P) :
    blockRow v X * scalarDiagonal (ι × n) p = blockRow v X := by
  have hp' (i : ι) : star (v i) * p = star (v i) := by
    simpa only [star_mul, hpstar] using congrArg star (hp i)
  ext i jk
  simp [scalarDiagonal, blockRow, mul_assoc, hp']

/-- Exact localized formula, including the separate finite residual.
The factor D(p) is on the output of S[B]; S need not respect that diagonal. -/
theorem evaluation_localized_factorization (S : P → P) (v : ι → P) (p z : P)
    (hp : ∀ i, p * v i = v i) (hz : ∀ i, v i * z = v i)
    (hq : IsStarProjection (residual v)) (X : Matrix m n P) :
    X.map (entryAverage S (residualColumn v)) * scalarDiagonal n z =
      ((blockRow v X).map S * scalarDiagonal (ι × n) p) * blockCol v +
        (X * scalarDiagonal n (residual v)).map S * scalarDiagonal n (residual v * z) := by
  rw [Matrix.mul_assoc, carrier_mul_blockCol v p hp, evaluated_blockRow_mul_blockCol]
  ext i k
  simp only [scalarDiagonal, Matrix.mul_diagonal, Matrix.add_apply, Matrix.map_apply]
  rw [entryAverage_residualColumn S v _ hq, add_mul]
  simp only [entryAverage, Finset.sum_mul, mul_assoc, hz]

end Blocks

end ExpectationGap.ColumnAveraging
