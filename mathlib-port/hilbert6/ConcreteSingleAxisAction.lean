import FaithfulPartialIsometryRow
import InducedNormalCorrespondence
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-!
# Realizing a weakly multiplicative arbitrary-index matrix as an action

Finite bounded matrix estimates build the operators. Multiplicativity
requires only that the matrix convolution sums converge coefficientwise;
the Hilbert-sum expansion then identifies their limit with the operator
product. No assumption of countability or absolute operator-norm sums is
made.
-/

noncomputable section

open scoped Classical InnerProductSpace ENNReal

namespace Candidate2SingleAxisAction

open Candidate2Induced Candidate2BoundedMatrix

variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem ext_of_blocks {U V : Family I H →L[ℂ] Family I H}
    (h : ∀ i j, block U i j = block V i j) : U = V := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro j
  apply ContinuousLinearMap.ext
  intro x
  ext i
  exact congrArg (fun T : H →L[ℂ] H => T x) (h i j)

omit [CompleteSpace H] in
/-- Reading a block is the same as testing on two coordinate singletons. -/
theorem inner_block (T : Family I H →L[ℂ] Family I H)
    (i j : I) (x y : H) :
    ⟪y, block T i j x⟫_ℂ =
      ⟪lp.single (E := fun _ : I => H) 2 i y, T (lp.single 2 j x)⟫_ℂ :=
  by
  rw [lp.inner_single_left (𝕜 := ℂ) (G := fun _ : I => H)]
  rfl

theorem block_star (T : Family I H →L[ℂ] Family I H) (i j : I) :
    block (star T) i j = star (block T j i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [inner_block, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [lp.inner_single_right (𝕜 := ℂ) (G := fun _ : I => H)]
  rfl

omit [CompleteSpace H] in
/-- Operator multiplication induces convergence of the coefficient-level
matrix product, indexed by finite subsets of the intermediate index. -/
theorem hasSum_block_mul_coefficient
    (U V : Family I H →L[ℂ] Family I H) (i j : I) (x y : H) :
    HasSum (fun k => ⟪y, block U i k (block V k j x)⟫_ℂ)
      ⟪y, block (U * V) i j x⟫_ℂ := by
  let v := V (lp.single (E := fun _ : I => H) 2 j x)
  let F : Family I H →L[ℂ] ℂ :=
    (innerSL ℂ y).comp ((lp.evalCLM ℂ (fun _ : I => H) 2 i).comp U)
  exact (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v).map F F.continuous

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Norm A]

/-- Exact weak-convolution and star laws for the single-axis array. -/
structure EntryLaws (M : A → I → I → (H →L[ℂ] H)) : Prop where
  zero : ∀ i j, M 0 i j = 0
  add : ∀ a b i j, M (a + b) i j = M a i j + M b i j
  smul : ∀ (c : ℂ) a i j, M (c • a) i j = c • M a i j
  star : ∀ a i j, M (star a) i j = star (M a j i)
  mul : ∀ a b i j (x y : H),
    HasSum (fun k => ⟪y, M a i k (M b k j x)⟫_ℂ) ⟪y, M (a * b) i j x⟫_ℂ

omit [CompleteSpace H] in
private theorem block_zero (i j : I) : block (0 : Family I H →L[ℂ] Family I H) i j = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change (0 : Family I H →L[ℂ] Family I H) (lp.single (E := fun _ : I => H) 2 j x) i = 0
  rw [zero_apply]
  rfl

omit [CompleteSpace H] in
private theorem block_add (U V : Family I H →L[ℂ] Family I H) (i j : I) :
    block (U + V) i j = block U i j + block V i j := rfl

omit [CompleteSpace H] in
private theorem block_smul (c : ℂ) (U : Family I H →L[ℂ] Family I H) (i j : I) :
    block (c • U) i j = c • block U i j := rfl

/-- Promote the coordinatewise data and boundedness to a genuine
nonunital star algebra hom, with the specified blocks and norm bound. -/
theorem exists_singleAxisAction
    (M : A → I → I → (H →L[ℂ] H)) (hM : EntryLaws M)
    (hbounded : ∀ a : A, ∃ T : Family I H →L[ℂ] Family I H,
      ‖T‖ ≤ ‖a‖ ∧ ∀ i j, block T i j = M a i j) :
    ∃ F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H),
      (∀ a, ‖F a‖ ≤ ‖a‖) ∧ ∀ a i j, block (F a) i j = M a i j := by
  choose T hnorm hblock using hbounded
  let F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H) :=
    { toFun := T
      map_zero' := ext_of_blocks fun i j => by rw [hblock, hM.zero, block_zero]
      map_add' := fun a b => ext_of_blocks fun i j => by
        rw [block_add, hblock, hblock, hblock, hM.add]
      map_smul' := fun c a => ext_of_blocks fun i j => by
        rw [block_smul, hblock, hblock, hM.smul]
        rfl
      map_star' := fun a => ext_of_blocks fun i j => by
        rw [block_star, hblock, hblock, hM.star]
      map_mul' := fun a b => ext_of_blocks fun i j => by
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        rw [hblock]
        have he := hasSum_block_mul_coefficient (T a) (T b) i j x y
        simp only [hblock] at he
        exact (hM.mul a b i j x y).unique he }
  exact ⟨F, hnorm, hblock⟩

end Candidate2SingleAxisAction

#print axioms Candidate2SingleAxisAction.ext_of_blocks
#print axioms Candidate2SingleAxisAction.inner_block
#print axioms Candidate2SingleAxisAction.block_star
#print axioms Candidate2SingleAxisAction.hasSum_block_mul_coefficient
#print axioms Candidate2SingleAxisAction.exists_singleAxisAction

open Filter
open scoped Topology
open Candidate2PartialRow

namespace Candidate2RowConvolution

variable {I E K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Partial sum of the range projections of the row. -/
def rowSum (v : I → E →L[ℂ] K) (s : Finset I) : K →L[ℂ] K :=
  ∑ k ∈ s, (v k).comp (v k).adjoint

theorem rowSum_apply (v : I → E →L[ℂ] K) (s : Finset I) (ξ : K) :
    rowSum v s ξ = ∑ k ∈ s, v k ((v k).adjoint ξ) := by
  simp only [rowSum, sum_apply, ContinuousLinearMap.comp_apply]

theorem norm_rowSum_le (v : I → E →L[ℂ] K)
    (hcontr : ∀ k, ‖v k‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0) (s : Finset I) :
    ‖rowSum v s‖ ≤ 1 := by
  apply (rowSum v s).opNorm_le_bound zero_le_one
  intro ξ
  rw [one_mul, rowSum_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (finite_synthesis_norm_sq_le v hcontr hortho s
    (fun i => (v i).adjoint ξ)).trans (finite_analysis_norm_sq_le v hcontr hortho s ξ)

theorem sum_entry_mul (v : I → E →L[ℂ] K) (X Y : K →L[ℂ] K)
    (s : Finset I) (i j : I) :
    (∑ k ∈ s, entry v X i k * entry v Y k j) =
      entry v (X * rowSum v s * Y) i j := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [entry, sum_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    rowSum_apply, map_sum]

theorem norm_entry_le (v : I → E →L[ℂ] K)
    (hcontr : ∀ k, ‖v k‖ ≤ 1) (X : K →L[ℂ] K) (i j : I) :
    ‖entry v X i j‖ ≤ ‖X‖ := by
  apply (entry v X i j).opNorm_le_bound (norm_nonneg X)
  intro ξ
  change ‖(v i).adjoint (X (v j ξ))‖ ≤ ‖X‖ * ‖ξ‖
  have hi : ‖(v i).adjoint‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hcontr i
  calc
    _ ≤ ‖X (v j ξ)‖ := ((v i).adjoint.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hi)
    _ ≤ ‖X‖ * ‖v j ξ‖ := X.le_opNorm _
    _ ≤ ‖X‖ * ‖ξ‖ := mul_le_mul_of_nonneg_left
      (((v j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hcontr j))) (norm_nonneg _)

theorem norm_sum_entry_mul_le (v : I → E →L[ℂ] K)
    (hcontr : ∀ k, ‖v k‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)
    (X Y : K →L[ℂ] K) (s : Finset I) (i j : I) :
    ‖∑ k ∈ s, entry v X i k * entry v Y k j‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [sum_entry_mul]
  apply (norm_entry_le v hcontr _ _ _).trans
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_rowSum_le v hcontr hortho s)))
    (norm_nonneg _))

/-- The exact weak convolution limit before transporting representation. -/
theorem hasSum_entry_mul_coefficient (v : I → E →L[ℂ] K) (Z X Y : K →L[ℂ] K)
    (hstrong : ∀ ξ : K, HasSum (fun k => v k ((v k).adjoint ξ)) (Z ξ))
    (hY : Z * Y = Y) (i j : I) (ξ η : E) :
    HasSum (fun k => ⟪η, (entry v X i k * entry v Y k j) ξ⟫_ℂ)
      ⟪η, entry v (X * Y) i j ξ⟫_ℂ := by
  let F := (innerSL ℂ η).comp ((v i).adjoint.comp X)
  have hs := (hstrong (Y (v j ξ))).map F F.continuous
  have he := congrArg (fun T : K →L[ℂ] K => T (v j ξ)) hY
  change Z (Y (v j ξ)) = Y (v j ξ) at he
  rw [he] at hs
  exact hs

variable {P H : Type*} [CStarAlgebra P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Transport the finite partial-product net across the corner
representation. The only topological premise is the bounded WOT
continuity for exactly these source and target representations. -/
theorem transport_row_convolution
    (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hπnormal : ∀ (u : Finset I → P) (a : P) (C : ℝ),
      (∀ s, ‖π₀ (u s)‖ ≤ C) → ‖π₀ a‖ ≤ C →
      Tendsto (fun s => ContinuousLinearMapWOT.ofCLM (π₀ (u s))) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (π₀ a))) →
      Tendsto (fun s => ContinuousLinearMapWOT.ofCLM (π (u s))) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (π a))))
    (v : I → E →L[ℂ] K) (hcontr : ∀ k, ‖v k‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)
    (Z X Y : K →L[ℂ] K)
    (hstrong : ∀ ξ : K, HasSum (fun k => v k ((v k).adjoint ξ)) (Z ξ))
    (hY : Z * Y = Y)
    (aX aY aXY : I → I → P)
    (hX : ∀ i j, π₀ (aX i j) = entry v X i j)
    (hY' : ∀ i j, π₀ (aY i j) = entry v Y i j)
    (hXY : ∀ i j, π₀ (aXY i j) = entry v (X * Y) i j)
    (i j : I) (ξ η : H) :
    HasSum (fun k => ⟪η, (π (aX i k) * π (aY k j)) ξ⟫_ℂ)
      ⟪η, π (aXY i j) ξ⟫_ℂ := by
  let u (s : Finset I) := ∑ k ∈ s, aX i k * aY k j
  have hu (s : Finset I) : π₀ (u s) = ∑ k ∈ s, entry v X i k * entry v Y k j := by
    simp only [u, map_sum, map_mul, hX, hY']
  have hbd (s : Finset I) : ‖π₀ (u s)‖ ≤ ‖X‖ * ‖Y‖ := by
    rw [hu]
    exact norm_sum_entry_mul_le v hcontr hortho X Y s i j
  have hlim : ‖π₀ (aXY i j)‖ ≤ ‖X‖ * ‖Y‖ := by
    rw [hXY]
    exact (norm_entry_le v hcontr _ _ _).trans (norm_mul_le _ _)
  have hsrc : Tendsto (fun s => ContinuousLinearMapWOT.ofCLM (π₀ (u s))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π₀ (aXY i j)))) := by
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    simp only [ContinuousLinearMapWOT.ofCLM_apply, hu, hXY, sum_apply, inner_sum]
    exact hasSum_entry_mul_coefficient v Z X Y hstrong hY i j x y
  have htgt := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
    (hπnormal u (aXY i j) _ hbd hlim hsrc) ξ η
  simpa only [HasSum, SummationFilter.unconditional_filter, ContinuousLinearMapWOT.ofCLM_apply,
    u, map_sum, map_mul, sum_apply, inner_sum] using htgt

end Candidate2RowConvolution

#print axioms Candidate2RowConvolution.norm_rowSum_le
#print axioms Candidate2RowConvolution.sum_entry_mul
#print axioms Candidate2RowConvolution.norm_sum_entry_mul_le
#print axioms Candidate2RowConvolution.hasSum_entry_mul_coefficient
#print axioms Candidate2RowConvolution.transport_row_convolution

namespace Candidate2SingleAxisAction

open Candidate2Induced Candidate2RowConvolution

variable {I E H K A P : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Ring A] [StarRing A] [Algebra ℂ A] [Norm A]
  [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]

/-- Bounded WOT continuity expressed on both concrete representations,
for the finite-set nets used to compute matrix products. -/
def PreservesBoundedWOT (I : Type*) (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (u : Finset I → P) (a : P) (C : ℝ),
    (∀ s, ‖π₀ (u s)‖ ≤ C) → ‖π₀ a‖ ≤ C →
    Tendsto (fun s => ContinuousLinearMapWOT.ofCLM (π₀ (u s))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π₀ a))) →
    Tendsto (fun s => ContinuousLinearMapWOT.ofCLM (π (u s))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π a)))

/-- Construct the actual bounded single-axis action of the large algebra
in the corner representation, from a full orthogonal partial row.
Existence of the row, verified corner membership of its entries,
faithfulness, and bounded WOT continuity are explicit inputs. -/
theorem exists_of_concrete_row
    (ι : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hι : ∀ a, ‖ι a‖ ≤ ‖a‖)
    (π₀ : P →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (π : P →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h₀ : Function.Injective π₀) (hπ : Function.Injective π)
    (hπnormal : PreservesBoundedWOT I π₀ π)
    (v : I → E →L[ℂ] K)
    (hcontr : ∀ k, ‖v k‖ ≤ 1)
    (hortho : ∀ i j, i ≠ j → (v i).adjoint.comp (v j) = 0)
    (Z : K →L[ℂ] K)
    (hstrong : ∀ ξ : K, HasSum (fun k => v k ((v k).adjoint ξ)) (Z ξ))
    (hZ : ∀ a, Z * ι a = ι a)
    (a : A → I → I → P) (ha : ∀ x i j, π₀ (a x i j) = entry v (ι x) i j) :
    ∃ F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H),
      (∀ x, ‖F x‖ ≤ ‖x‖) ∧ ∀ x i j, block (F x) i j = π (a x i j) := by
  have hzero i j : a 0 i j = 0 := by
    apply h₀
    rw [ha, map_zero, map_zero]
    apply ContinuousLinearMap.ext
    intro ξ
    simp [entry]
  have hadd x y i j : a (x + y) i j = a x i j + a y i j := by
    apply h₀
    rw [map_add, ha, ha, ha, map_add]
    apply ContinuousLinearMap.ext
    intro ξ
    simp [entry]
  have hsmul (c : ℂ) x i j : a (c • x) i j = c • a x i j := by
    apply h₀
    rw [map_smul, ha, ha, map_smul]
    apply ContinuousLinearMap.ext
    intro ξ
    simp [entry]
  have hstar x i j : a (star x) i j = star (a x j i) := by
    apply h₀
    rw [map_star, ha, ha, map_star]
    simp only [entry, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  apply exists_singleAxisAction (fun x i j => π (a x i j))
  · constructor
    · intro i j; rw [hzero, map_zero]
    · intro x y i j; rw [hadd, map_add]
    · intro c x i j; rw [hsmul, map_smul]
    · intro x i j; rw [hstar, map_star]
    · intro x y i j ξ η
      exact transport_row_convolution π₀ π hπnormal v hcontr hortho Z (ι x) (ι y)
        hstrong (hZ y) (a x) (a y) (a (x * y)) (ha x) (ha y)
        (fun k l => by rw [ha, map_mul]) i j ξ η
  · intro x
    obtain ⟨T, hT, hentry⟩ := Candidate2FaithfulRow.exists_faithful_partial_row_matrix
      π₀ π h₀ hπ (a x) (ι x) v hcontr hortho (ha x)
    exact ⟨T, hT.trans (hι x), fun i j => ContinuousLinearMap.ext (hentry i j)⟩

end Candidate2SingleAxisAction

#print axioms Candidate2SingleAxisAction.exists_of_concrete_row
