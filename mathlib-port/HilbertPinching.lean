import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hilbert-space pinching by two commuting projection families

The two families can be the left and right actions of a finite partition
in a Hilbert correspondence. The results are finite Hilbert-space
identities; they assert neither existence of a correspondence nor the
absence of central vectors.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

namespace Candidate2Pinch

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite family of pairwise orthogonal star projections on one Hilbert space. -/
structure OrthogonalProjectionsOn [CompleteSpace H] (s : Finset ι) (P : ι → H →L[ℂ] H) : Prop where
  projection : ∀ i ∈ s, IsStarProjection (P i)
  orthogonal : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0

/-- An orthogonal finite family resolving the identity. -/
structure ProjectionPartitionOn [CompleteSpace H] (s : Finset ι) (P : ι → H →L[ℂ] H) :
    Prop extends OrthogonalProjectionsOn s P where
  sum_eq_one : ∑ i ∈ s, P i = 1

/-- Finite Pythagoras for vectors; no completeness of the space is needed. -/
theorem norm_sq_sum_orthogonal (s : Finset ι) (v : ι → H)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hz : ⟪v i, ∑ j ∈ s, v j⟫_ℂ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun j hj =>
          hv i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
            (fun he => hi (he.symm ▸ hj))
      calc
        _ = ‖v i‖ ^ 2 + ‖∑ j ∈ s, v j‖ ^ 2 := by
          simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
        _ = _ := by
          rw [ih fun j hj k hk hjk =>
            hv j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk]

variable [CompleteSpace H]
variable {s : Finset ι} {t : Finset κ}

theorem OrthogonalProjectionsOn.sum_isStarProjection {P : ι → H →L[ℂ] H}
    (hP : OrthogonalProjectionsOn s P) :
    IsStarProjection (∑ i ∈ s, P i) := by
  classical
  refine ⟨?_, ?_⟩
  · change (∑ i ∈ s, P i) * (∑ i ∈ s, P i) = ∑ i ∈ s, P i
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hP.orthogonal i hi j hj hji.symm)]
    exact (hP.projection i hi).isIdempotentElem.eq
  · change star (∑ i ∈ s, P i) = ∑ i ∈ s, P i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i hi => (hP.projection i hi).isSelfAdjoint.star_eq

theorem OrthogonalProjectionsOn.inner_eq_zero {P : ι → H →L[ℂ] H}
    (hP : OrthogonalProjectionsOn s P) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (x y : H) : ⟪P i x, P j y⟫_ℂ = 0 := by
  rw [← adjoint_inner_right, ← star_eq_adjoint, (hP.projection i hi).isSelfAdjoint.star_eq]
  change ⟪x, (P i * P j) y⟫_ℂ = 0
  rw [hP.orthogonal i hi j hj hij, zero_apply, inner_zero_right]

theorem OrthogonalProjectionsOn.norm_sq_sum_apply {P : ι → H →L[ℂ] H}
    (hP : OrthogonalProjectionsOn s P) (x : H) :
    ‖(∑ i ∈ s, P i) x‖ ^ 2 = ∑ i ∈ s, ‖P i x‖ ^ 2 := by
  rw [sum_apply]
  exact norm_sq_sum_orthogonal s _ fun _ hi _ hj hne => hP.inner_eq_zero hi hj hne x x

theorem IsStarProjection.norm_apply_le {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖P x‖ ≤ ‖x‖ :=
  (P.le_opNorm x).trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg x))

theorem OrthogonalProjectionsOn.norm_sum_apply_le {P : ι → H →L[ℂ] H}
    (hP : OrthogonalProjectionsOn s P) (x : H) :
    ‖(∑ i ∈ s, P i) x‖ ≤ ‖x‖ :=
  IsStarProjection.norm_apply_le hP.sum_isStarProjection x

theorem ProjectionPartitionOn.norm_sq_sum {P : ι → H →L[ℂ] H}
    (hP : ProjectionPartitionOn s P) (x : H) :
    ‖x‖ ^ 2 = ∑ i ∈ s, ‖P i x‖ ^ 2 := by
  simpa only [hP.sum_eq_one, one_apply_eq_self] using hP.toOrthogonalProjectionsOn.norm_sq_sum_apply x

/-- Orthogonal decomposition into the range of a projection and its orthogonal complement. -/
theorem projection_pythagoras {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have he : P (P x) = P x := congrArg (fun f : H →L[ℂ] H => f x) hP.isIdempotentElem.eq
  have hz : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [← adjoint_inner_right, ← star_eq_adjoint, hP.isSelfAdjoint.star_eq]
    simp only [map_sub, he, sub_self, inner_zero_right]
  have hs : P x + (x - P x) = x := by abel
  simpa only [hs, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) hz

/-- Conjugation is not needed for the mixed matrix coefficient: the
coefficient of two commuting projections is exactly the squared block norm. -/
theorem commuting_projections_inner_eq_norm_sq {P Q : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hc : Commute P Q) (x : H) :
    ⟪P x, Q x⟫_ℂ = ((‖(P * Q) x‖ : ℝ) : ℂ) ^ 2 := by
  let R := P * Q
  have hR := hP.mul hQ hc
  have hr : R (R x) = R x := congrArg (fun f : H →L[ℂ] H => f x) hR.isIdempotentElem.eq
  calc
    ⟪P x, Q x⟫_ℂ = ⟪x, R x⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, hP.isSelfAdjoint.star_eq]
      rfl
    _ = ⟪R x, R x⟫_ℂ := by
      rw [← adjoint_inner_right (A := R) (x := x), ← star_eq_adjoint, hR.isSelfAdjoint.star_eq, hr]
    _ = _ := inner_self_eq_norm_sq_to_K _

omit [CompleteSpace H] in
private theorem mul_mul_reorder {a b c d : H →L[ℂ] H} (h : Commute c b) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc
    _ = a * (b * c) * d := by simp only [mul_assoc]
    _ = _ := by rw [← h.eq]; simp only [mul_assoc]

/-- Both families resolve an orthogonal grid, without requiring that they
use the same indexing set. -/
theorem joint_orthogonal_projections {L : ι → H →L[ℂ] H} {R : κ → H →L[ℂ] H}
    (hL : OrthogonalProjectionsOn s L) (hR : OrthogonalProjectionsOn t R)
    (hc : ∀ i ∈ s, ∀ j ∈ t, Commute (L i) (R j)) :
    OrthogonalProjectionsOn (s ×ˢ t) (fun ij => L ij.1 * R ij.2) := by
  refine ⟨?_, ?_⟩
  · intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact (hL.projection ij.1 hi).mul (hR.projection ij.2 hj) (hc ij.1 hi ij.2 hj)
  · intro ij hij kl hkl hne
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp hkl
    rw [mul_mul_reorder (hc kl.1 hk ij.2 hj)]
    by_cases h : ij.1 = kl.1
    · rw [hR.orthogonal ij.2 hj kl.2 hl (fun e => hne (Prod.ext h e)), mul_zero]
    · rw [hL.orthogonal ij.1 hi kl.1 hk h, zero_mul]

theorem joint_projection_partition {L : ι → H →L[ℂ] H} {R : κ → H →L[ℂ] H}
    (hL : ProjectionPartitionOn s L) (hR : ProjectionPartitionOn t R)
    (hc : ∀ i ∈ s, ∀ j ∈ t, Commute (L i) (R j)) :
    ProjectionPartitionOn (s ×ˢ t) (fun ij => L ij.1 * R ij.2) := by
  refine ⟨joint_orthogonal_projections hL.toOrthogonalProjectionsOn hR.toOrthogonalProjectionsOn hc, ?_⟩
  rw [Finset.sum_product, ← Finset.sum_mul_sum, hL.sum_eq_one, hR.sum_eq_one, mul_one]

theorem joint_norm_sq_sum {L : ι → H →L[ℂ] H} {R : κ → H →L[ℂ] H}
    (hL : ProjectionPartitionOn s L) (hR : ProjectionPartitionOn t R)
    (hc : ∀ i ∈ s, ∀ j ∈ t, Commute (L i) (R j)) (x : H) :
    ‖x‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ t, ‖(L i * R j) x‖ ^ 2 := by
  simpa only [Finset.sum_product] using (joint_projection_partition hL hR hc).norm_sq_sum x

/-- The diagonal of the two commuting projection decompositions. -/
def pinch (s : Finset ι) (L R : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ i ∈ s, L i * R i

section Pinch

variable {L R : ι → H →L[ℂ] H}
variable (hL : OrthogonalProjectionsOn s L) (hR : OrthogonalProjectionsOn s R)
variable (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (L i) (R j))
include hL hR hc

theorem diagonal_orthogonal_projections : OrthogonalProjectionsOn s (fun i => L i * R i) := by
  have hj := joint_orthogonal_projections hL hR hc
  refine ⟨fun i hi => hj.projection (i, i) (Finset.mem_product.mpr ⟨hi, hi⟩), ?_⟩
  intro i hi j hj' hne
  exact hj.orthogonal (i, i) (Finset.mem_product.mpr ⟨hi, hi⟩)
    (j, j) (Finset.mem_product.mpr ⟨hj', hj'⟩) (fun he => hne (congrArg Prod.fst he))

/-- The diagonal pinch is a star projection, hence an orthogonal projection. -/
theorem pinch_isStarProjection : IsStarProjection (pinch s L R) :=
  (diagonal_orthogonal_projections hL hR hc).sum_isStarProjection

theorem pinch_is_orthogonal_projection :
    ∃ (_ : (pinch s L R).range.HasOrthogonalProjection),
      pinch s L R = (pinch s L R).range.starProjection :=
  isStarProjection_iff_eq_starProjection_range.mp (pinch_isStarProjection hL hR hc)

theorem norm_sq_pinch (x : H) :
    ‖pinch s L R x‖ ^ 2 = ∑ i ∈ s, ‖(L i * R i) x‖ ^ 2 :=
  (diagonal_orthogonal_projections hL hR hc).norm_sq_sum_apply x

theorem norm_pinch_le (x : H) : ‖pinch s L R x‖ ≤ ‖x‖ :=
  IsStarProjection.norm_apply_le (pinch_isStarProjection hL hR hc) x

theorem pinch_pythagoras (x : H) :
    ‖x‖ ^ 2 = (∑ i ∈ s, ‖(L i * R i) x‖ ^ 2) + ‖x - pinch s L R x‖ ^ 2 := by
  rw [← norm_sq_pinch hL hR hc]
  exact projection_pythagoras (pinch_isStarProjection hL hR hc) x

end Pinch

/-- If an operator of norm at most two annihilates the range of a pinch,
a displacement of at least half the original norm costs at least a
sixteenth of the squared energy in the complementary subspace. -/
theorem projection_norm_sq_le_fifteen_sixteenths {P M : H →L[ℂ] H}
    (hP : IsStarProjection P) (hMP : M * P = 0) (hM : ‖M‖ ≤ 2)
    (x : H) (hmove : ‖x‖ / 2 ≤ ‖M x‖) :
    ‖P x‖ ^ 2 ≤ (15 / 16 : ℝ) * ‖x‖ ^ 2 := by
  have hz : M (P x) = 0 := congrArg (fun f : H →L[ℂ] H => f x) hMP
  have he : M (x - P x) = M x := by rw [map_sub, hz, sub_zero]
  have hest : ‖M x‖ ≤ 2 * ‖x - P x‖ := by
    rw [← he]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hr : ‖x‖ / 4 ≤ ‖x - P x‖ := by linarith only [hest, hmove]
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ ‖x‖ / 4) (norm_nonneg _)).2 hr
  nlinarith only [projection_pythagoras hP x, hsq]

section FiniteStep

variable {L R : ι → H →L[ℂ] H}

theorem left_mul_pinch (hL : OrthogonalProjectionsOn s L) (i : ι) (hi : i ∈ s) :
    L i * pinch s L R = L i * R i := by
  classical
  unfold pinch
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [← mul_assoc, (hL.projection i hi).isIdempotentElem.eq]
  · intro j hj hji
    rw [← mul_assoc, hL.orthogonal i hi j hj hji.symm, zero_mul]

theorem right_mul_pinch (hR : OrthogonalProjectionsOn s R)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (L i) (R j)) (i : ι) (hi : i ∈ s) :
    R i * pinch s L R = L i * R i := by
  classical
  unfold pinch
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [← mul_assoc, ← (hc i hi i hi).eq, mul_assoc, (hR.projection i hi).isIdempotentElem.eq]
  · intro j hj hji
    rw [← mul_assoc, ← (hc j hj i hi).eq, mul_assoc, hR.orthogonal i hi j hj hji.symm, mul_zero]

/-- The pinch fixes exactly the vectors on which the two partitions agree. -/
theorem pinch_apply_eq_self_iff (hL : ProjectionPartitionOn s L) (hR : OrthogonalProjectionsOn s R)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (L i) (R j)) (x : H) :
    pinch s L R x = x ↔ ∀ i ∈ s, L i x = R i x := by
  constructor
  · intro h i hi
    have hl := congrArg (fun f : H →L[ℂ] H => f x)
      (left_mul_pinch (R := R) hL.toOrthogonalProjectionsOn i hi)
    have hr := congrArg (fun f : H →L[ℂ] H => f x) (right_mul_pinch hR hc i hi)
    change L i (pinch s L R x) = (L i * R i) x at hl
    change R i (pinch s L R x) = (L i * R i) x at hr
    simpa only [h] using hl.trans hr.symm
  · intro h
    rw [pinch, sum_apply]
    calc
      _ = ∑ i ∈ s, L i x := by
        refine Finset.sum_congr rfl fun i hi => ?_
        change L i (R i x) = L i x
        rw [← h i hi]
        exact congrArg (fun f : H →L[ℂ] H => f x) (hL.projection i hi).isIdempotentElem.eq
      _ = x := by rw [← sum_apply, hL.sum_eq_one, one_apply_eq_self]

/-- A finite step operator supported on an orthogonal projection family. -/
def step (s : Finset ι) (P : ι → H →L[ℂ] H) (c : ι → ℂ) : H →L[ℂ] H :=
  ∑ i ∈ s, c i • P i

omit [CompleteSpace H] in
theorem step_apply (P : ι → H →L[ℂ] H) (c : ι → ℂ) (x : H) :
    step s P c x = ∑ i ∈ s, c i • P i x := by
  simp only [step, sum_apply, smul_apply]

theorem norm_step_le_one {P : ι → H →L[ℂ] H} (hP : OrthogonalProjectionsOn s P) (c : ι → ℂ)
    (hcoeff : ∀ i ∈ s, ‖c i‖ ≤ 1) : ‖step s P c‖ ≤ 1 := by
  refine (step s P c).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  calc
    _ = ∑ i ∈ s, ‖c i • P i x‖ ^ 2 := by
      rw [step_apply]
      refine norm_sq_sum_orthogonal s _ fun i hi j hj hne => ?_
      simp only [inner_smul_left, inner_smul_right, hP.inner_eq_zero hi hj hne, mul_zero]
    _ ≤ ∑ i ∈ s, ‖P i x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff i hi)
    _ = ‖(∑ i ∈ s, P i) x‖ ^ 2 := (hP.norm_sq_sum_apply x).symm
    _ ≤ _ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hP.norm_sum_apply_le x)

theorem step_difference_mul_pinch_eq_zero
    (hL : OrthogonalProjectionsOn s L) (hR : OrthogonalProjectionsOn s R)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (L i) (R j)) (c : ι → ℂ) :
    (step s L c - step s R c) * pinch s L R = 0 := by
  simp only [sub_mul, step, Finset.sum_mul, smul_mul_assoc]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [left_mul_pinch hL i hi, right_mul_pinch hR hc i hi]

/-- Quantitative Hilbert-space contraction from a bounded finite-step
commutator that moves a vector by at least half its norm. -/
theorem norm_sq_pinch_le_fifteen_sixteenths
    (hL : OrthogonalProjectionsOn s L) (hR : OrthogonalProjectionsOn s R)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (L i) (R j)) (c : ι → ℂ)
    (hcoeff : ∀ i ∈ s, ‖c i‖ ≤ 1) (x : H)
    (hmove : ‖x‖ / 2 ≤ ‖(step s L c - step s R c) x‖) :
    ‖pinch s L R x‖ ^ 2 ≤ (15 / 16 : ℝ) * ‖x‖ ^ 2 := by
  refine projection_norm_sq_le_fifteen_sixteenths (pinch_isStarProjection hL hR hc)
    (step_difference_mul_pinch_eq_zero hL hR hc c) ?_ x hmove
  exact (norm_sub_le _ _).trans (by
    have hh := add_le_add (norm_step_le_one hL c hcoeff) (norm_step_le_one hR c hcoeff)
    norm_num at hh
    exact hh)

end FiniteStep

omit [CompleteSpace H] in
/-- A refined block on both sides is supported in its coarse diagonal block. -/
theorem joint_block_mul_coarse {L R l r : H →L[ℂ] H} (hL : l * L = l) (hR : r * R = r)
    (hcomm : Commute L r) : (l * r) * (L * R) = l * r := by
  rw [mul_mul_reorder hcomm, hL, hR]

/-- A uniform local energy estimate on each coarse block lifts to the
whole refined operator. The refined index keeps the parent of each block. -/
theorem refined_norm_sq_le {P : ι → H →L[ℂ] H} (hP : OrthogonalProjectionsOn s P)
    (t : ι → Finset κ) {Q : (Σ _ : ι, κ) → H →L[ℂ] H}
    (hQ : OrthogonalProjectionsOn (s.sigma t) Q)
    (hsub : ∀ i ∈ s, ∀ j ∈ t i, Q ⟨i, j⟩ * P i = Q ⟨i, j⟩)
    (x : H) (r : ℝ)
    (hlocal : ∀ i ∈ s, ‖(∑ j ∈ t i, Q ⟨i, j⟩) (P i x)‖ ^ 2 ≤ r * ‖P i x‖ ^ 2) :
    ‖(∑ ij ∈ s.sigma t, Q ij) x‖ ^ 2 ≤ r * ‖(∑ i ∈ s, P i) x‖ ^ 2 := by
  rw [hQ.norm_sq_sum_apply, hP.norm_sq_sum_apply, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hQi : OrthogonalProjectionsOn (t i) (fun j => Q ⟨i, j⟩) := by
    refine ⟨fun j hj => hQ.projection ⟨i, j⟩ (Finset.mem_sigma.mpr ⟨hi, hj⟩), ?_⟩
    intro j hj k hk hne
    exact hQ.orthogonal ⟨i, j⟩ (Finset.mem_sigma.mpr ⟨hi, hj⟩)
      ⟨i, k⟩ (Finset.mem_sigma.mpr ⟨hi, hk⟩) (fun he => hne (congrArg (fun p => p.2) he))
  calc
    _ = ‖(∑ j ∈ t i, Q ⟨i, j⟩) (P i x)‖ ^ 2 := by
      rw [hQi.norm_sq_sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      change ‖Q ⟨i, j⟩ x‖ ^ 2 = ‖(Q ⟨i, j⟩ * P i) x‖ ^ 2
      rw [hsub i hi j hj]
    _ ≤ _ := hlocal i hi

end Candidate2Pinch
