import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bounded single-axis matrices from finite rectangular estimates

An arbitrary array of bounded operator entries acts on finite-support
vectors one row at a time. A uniform finite rectangular estimate extends
that action to a bounded operator on the whole arbitrary-index Hilbert sum.
The estimate is an explicit input, to be supplied by the partial-isometry
row and the finite matrix norm of the specific support-corner application.
-/

noncomputable section

open Set Topology
open scoped Classical ENNReal

namespace Candidate2BoundedMatrix

variable {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev HilbertSum (I H : Type*) [NormedAddCommGroup H] := lp (fun _ : I => H) 2

/-- The finite support vectors as vectors of the Hilbert sum. -/
def finsuppInclusion : (I →₀ H) →ₗ[ℂ] HilbertSum I H :=
  Finsupp.lsum ℂ (fun i => lp.lsingle (E := fun _ : I => H) (𝕜 := ℂ) 2 i)

@[simp] theorem finsuppInclusion_single (i : I) (v : H) :
    finsuppInclusion (Finsupp.single i v) = lp.single 2 i v :=
  by simp [finsuppInclusion]

/-- The usual finite-coordinate norm is exactly the Hilbert-sum norm. -/
theorem norm_finsuppInclusion_sq (x : I →₀ H) :
    ‖finsuppInclusion x‖ ^ 2 = ∑ i ∈ x.support, ‖x i‖ ^ (2 : ℕ) := by
  have he : finsuppInclusion x = ∑ i ∈ x.support, lp.single 2 i (x i) := rfl
  rw [he]
  simpa [Real.rpow_natCast] using
    (lp.norm_sum_single (E := fun _ : I => H) (p := 2) (by norm_num) (fun i => x i) x.support)

theorem denseRange_finsuppInclusion : DenseRange (finsuppInclusion (I := I) (H := H)) := by
  intro x
  have hsum := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  apply mem_closure_of_tendsto hsum
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
  simp only [map_sum, finsuppInclusion_single]

/-- Entrywise multiplication of the array with a finitely-supported input,
interpreted as a linear map to one output coordinate. -/
def finiteRow (A : I → I → (H →L[ℂ] H)) (i : I) : (I →₀ H) →ₗ[ℂ] H :=
  Finsupp.lsum ℂ (fun j => (A i j).toLinearMap)

@[simp] theorem finiteRow_single (A : I → I → (H →L[ℂ] H)) (i j : I) (v : H) :
    finiteRow A i (Finsupp.single j v) = A i j v :=
  Finsupp.lsum_single ℂ _ j v

/-- A uniform square-sum bound on each finite output set. -/
def HasFiniteBound (A : I → I → (H →L[ℂ] H)) (C : ℝ) : Prop :=
  ∀ x : I →₀ H, ∀ s : Finset I,
    ∑ i ∈ s, ‖finiteRow A i x‖ ^ (2 : ℕ) ≤ C ^ 2 * ‖finsuppInclusion x‖ ^ 2

/-- The output is square summable, by the uniform bound on partial sums. -/
def matrixOnFinsupp (A : I → I → (H →L[ℂ] H)) {C : ℝ}
    (h : HasFiniteBound A C) : (I →₀ H) →ₗ[ℂ] HilbertSum I H where
  toFun x := ⟨fun i => finiteRow A i x, by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have hs := summable_of_sum_le (fun i => sq_nonneg ‖finiteRow A i x‖) (h x)
    simpa [Real.rpow_natCast] using hs⟩
  map_add' x y := by
    ext i
    exact map_add (finiteRow A i) x y
  map_smul' c x := by
    ext i
    exact map_smul (finiteRow A i) c x

theorem norm_matrixOnFinsupp_le (A : I → I → (H →L[ℂ] H)) {C : ℝ}
    (hC : 0 ≤ C) (h : HasFiniteBound A C) (x : I →₀ H) :
    ‖matrixOnFinsupp A h x‖ ≤ C * ‖finsuppInclusion x‖ := by
  refine lp.norm_le_of_tsum_le (p := 2) (by norm_num) (mul_nonneg hC (norm_nonneg _)) ?_
  have he := Real.tsum_le_of_sum_le (fun i => sq_nonneg ‖finiteRow A i x‖) (h x)
  simpa [matrixOnFinsupp, Real.rpow_natCast, mul_pow] using he

variable [CompleteSpace H]

/-- The prescribed array extends to a genuine bounded Hilbert-space
operator, with norm no larger than the uniform finite bound. -/
theorem exists_bounded_matrix (A : I → I → (H →L[ℂ] H)) {C : ℝ}
    (hC : 0 ≤ C) (h : HasFiniteBound A C) :
    ∃ T : HilbertSum I H →L[ℂ] HilbertSum I H, ‖T‖ ≤ C ∧
      ∀ i j (v : H), T (lp.single 2 j v) i = A i j v := by
  let F := matrixOnFinsupp A h
  let e := finsuppInclusion (I := I) (H := H)
  have hd : DenseRange e := denseRange_finsuppInclusion
  have hb : ∀ x, ‖F x‖ ≤ C * ‖e x‖ := norm_matrixOnFinsupp_le A hC h
  let T := F.extendOfNorm e
  refine ⟨T, LinearMap.opNorm_extendOfNorm_le hd hC hb, ?_⟩
  intro i j v
  have he := LinearMap.extendOfNorm_eq hd ⟨C,hb⟩ (Finsupp.single j v)
  change T (e (Finsupp.single j v)) = _ at he
  rw [← finsuppInclusion_single, he]
  exact finiteRow_single A i j v

/-- Concrete finite-rectangle form of the extension criterion. -/
theorem exists_bounded_matrix_of_rectangles (A : I → I → (H →L[ℂ] H)) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ (x : I →₀ H) (s : Finset I),
      ∑ i ∈ s, ‖∑ j ∈ x.support, A i j (x j)‖ ^ (2 : ℕ) ≤
        C ^ 2 * (∑ j ∈ x.support, ‖x j‖ ^ (2 : ℕ))) :
    ∃ T : HilbertSum I H →L[ℂ] HilbertSum I H, ‖T‖ ≤ C ∧
      ∀ i j (v : H), T (lp.single 2 j v) i = A i j v := by
  apply exists_bounded_matrix A hC
  intro x s
  rw [norm_finsuppInclusion_sq]
  exact h x s

end Candidate2BoundedMatrix

#print axioms Candidate2BoundedMatrix.norm_finsuppInclusion_sq
#print axioms Candidate2BoundedMatrix.denseRange_finsuppInclusion
#print axioms Candidate2BoundedMatrix.norm_matrixOnFinsupp_le
#print axioms Candidate2BoundedMatrix.exists_bounded_matrix

#print axioms Candidate2BoundedMatrix.exists_bounded_matrix_of_rectangles
