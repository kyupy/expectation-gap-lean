import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The rectangular vertical-stack estimates for the intrinsic column
averaging argument. The codomain uses the Hilbert (ℓ²) sum, never the
default sup norm on a product. -/

open scoped InnerProduct

namespace ExpectationGap.OrthogonalStack

variable {H K L : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Vertical stacking into the ℓ² sum of the two codomains. -/
noncomputable def stack (B : H →L[ℂ] K) (C : H →L[ℂ] L) :
    H →L[ℂ] WithLp 2 (K × L) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K L).symm.toContinuousLinearMap.comp (B.prod C)

@[simp] theorem norm_stack_apply_sq (B : H →L[ℂ] K) (C : H →L[ℂ] L) (x : H) :
    ‖stack B C x‖ ^ 2 = ‖B x‖ ^ 2 + ‖C x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

variable [CompleteSpace H]

/-- Two contractions supported on orthogonal initial projections have a
contractive vertical stack. The codomains need not be the same. -/
theorem norm_stack_le_one (B : H →L[ℂ] K) (C : H →L[ℂ] L)
    (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0)
    (hsB : B.comp p = B) (hsC : C.comp q = C) :
    ‖stack B C‖ ≤ 1 := by
  refine (stack B C).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_stack_apply_sq]
  have hpxqx : p (q x) = 0 := DFunLike.congr_fun hpq x
  have horth : inner ℂ (p x) (q x) = 0 := by
    rw [← p.adjoint_inner_right, hp.isSelfAdjoint.adjoint_eq, hpxqx, inner_zero_right]
  have hsum : ‖p x + q x‖ ^ 2 = ‖p x‖ ^ 2 + ‖q x‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hBn : ‖B x‖ ≤ ‖p x‖ := by
    have he : B (p x) = B x := DFunLike.congr_fun hsB x
    rw [← he, ← one_mul ‖p x‖]
    exact B.le_of_opNorm_le hB (p x)
  have hCn : ‖C x‖ ≤ ‖q x‖ := by
    have he : C (q x) = C x := DFunLike.congr_fun hsC x
    rw [← he, ← one_mul ‖q x‖]
    exact C.le_of_opNorm_le hC (q x)
  have htot : ‖p x + q x‖ ≤ ‖x‖ := by
    simpa only [add_apply, one_mul] using
      (p + q).le_of_opNorm_le (IsStarProjection.norm_le (p + q) (hp.add hq hpq)) x
  calc
    ‖B x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖p x‖ ^ 2 + ‖q x‖ ^ 2 :=
      add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hBn)
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hCn)
    _ = ‖p x + q x‖ ^ 2 := hsum.symm
    _ ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 htot

/-- On a nonzero projection range where the second row has lower bound b,
the compressed stack has squared operator norm at least the first
compressed norm squared plus b². No norm attainment is assumed. -/
theorem norm_stack_comp_sq_ge (B : H →L[ℂ] K) (C : H →L[ℂ] L)
    {f : H →L[ℂ] H} (hf : IsStarProjection f) (hf0 : f ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) (hlower : ∀ y : H, f y = y → b * ‖y‖ ≤ ‖C y‖) :
    ‖B.comp f‖ ^ 2 + b ^ 2 ≤ ‖(stack B C).comp f‖ ^ 2 := by
  let M := ‖(stack B C).comp f‖
  have hM : 0 ≤ M := norm_nonneg ((stack B C).comp f)
  have hff (x : H) : f (f x) = f x := DFunLike.congr_fun hf.isIdempotentElem.eq x
  have henergy (y : H) (hy : f y = y) :
      ‖B y‖ ^ 2 + (b * ‖y‖) ^ 2 ≤ (M * ‖y‖) ^ 2 := by
    calc
      ‖B y‖ ^ 2 + (b * ‖y‖) ^ 2 ≤ ‖B y‖ ^ 2 + ‖C y‖ ^ 2 :=
        add_le_add_right ((sq_le_sq₀ (mul_nonneg hb (norm_nonneg _)) (norm_nonneg _)).2
          (hlower y hy)) _
      _ = ‖stack B C y‖ ^ 2 := (norm_stack_apply_sq B C y).symm
      _ ≤ (M * ‖y‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).2 <| by
        simpa only [ContinuousLinearMap.comp_apply, hy] using ((stack B C).comp f).le_opNorm y
  obtain ⟨x, hx⟩ : ∃ x : H, f x ≠ 0 := by
    by_contra! h
    exact hf0 (ContinuousLinearMap.ext fun x => h x)
  have hbM : b ≤ M := by
    have hs := henergy (f x) (hff x)
    have hpow : (b * ‖f x‖) ^ 2 ≤ (M * ‖f x‖) ^ 2 :=
      le_trans (le_add_of_nonneg_left (sq_nonneg ‖B (f x)‖)) hs
    have hmul := (sq_le_sq₀ (mul_nonneg hb (norm_nonneg _))
      (mul_nonneg hM (norm_nonneg _))).mp hpow
    exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hx)
  let d := M ^ 2 - b ^ 2
  have hd : 0 ≤ d := sub_nonneg.mpr ((sq_le_sq₀ hb hM).2 hbM)
  have hBd : ‖B.comp f‖ ≤ Real.sqrt d := by
    refine (B.comp f).opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hd]
    have hev := henergy (f v) (hff v)
    simp only [mul_pow] at hev
    have h₁ : ‖B (f v)‖ ^ 2 ≤ d * ‖f v‖ ^ 2 := by
      dsimp [d]
      linarith only [hev]
    have h₂ : ‖f v‖ ≤ ‖v‖ := by
      simpa only [one_mul] using f.le_of_opNorm_le (IsStarProjection.norm_le f hf) v
    exact h₁.trans <| mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h₂) hd
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hBd
  rw [Real.sq_sqrt hd] at hsq
  exact le_sub_iff_add_le.mp hsq

end ExpectationGap.OrthogonalStack
