import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import FiniteStepEffects
import RectangularObservation
import OrthogonalStack

/-!
# Localized rectangular norm equality implies right modularity

A nonzero coefficient R(x(1-e))e admits a nonzero spectral subprojection
under e. The two finite rectangular tests supported on this subprojection
and on the complement of e form a contractive vertical ℓ² stack. Their
genuine Hilbert operator norms contradict equality of the two localized
suprema. Projection modularity then extends to the entire algebra by
finite self-adjoint step approximation. The norm equality itself is an
explicit hypothesis; no normality is assumed or concluded.
-/

open Set Topology
open scoped BigOperators InnerProductSpace CStarAlgebra
namespace ExpectationGap.LocalizedRightModularity
open RectangularObservation
attribute [local instance] Candidate2Spectral.vonNeumann_isClosed
section Abstract

variable {A : Type*} [CStarAlgebra A]

/-- The binary effect cut applied to the normalized positive operator
produces a nonzero projection beneath its initial support and a strict
lower bound on the resulting compression. -/
theorem exists_lower_projection_of_effect_split [PartialOrder A] [StarOrderedRing A]
    (hsplit : ∀ a : A, 0 ≤ a → a ≤ 1 →
      ∃ p : A, IsStarProjection p ∧ 0 ≤ a + a - p ∧ a + a - p ≤ 1)
    {e a : A} (he : IsStarProjection e) (ha₀ : 0 ≤ a) (ha : a ≠ 0) (hae : a * e = a) :
    ∃ f : A, IsStarProjection f ∧ f ≠ 0 ∧ e * f = f ∧ f * e = f ∧
      (‖a‖ / 2 : ℝ) • f ≤ f * a * f := by
  have hn := norm_pos_iff.mpr ha
  let t : A := ‖a‖⁻¹ • a
  have ht₀ : 0 ≤ t := smul_nonneg (inv_nonneg.mpr hn.le) ha₀
  have htn : ‖t‖ = 1 := by
    rw [show t = ‖a‖⁻¹ • a from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have ht₁ : t ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ ht₀).mp htn.le
  obtain ⟨f, hf, hfl₀, hfl₁⟩ := hsplit t ht₀ ht₁
  have hfle : f ≤ t + t := sub_nonneg.mp hfl₀
  have hfne : f ≠ 0 := by
    intro h
    rw [h, sub_zero] at hfl₁
    have hn' := (CStarAlgebra.norm_le_one_iff_of_nonneg (t + t) (add_nonneg ht₀ ht₀)).mpr hfl₁
    rw [← two_smul ℝ t, norm_smul, htn, mul_one] at hn'
    norm_num at hn'
  let q : A := 1 - e
  have hq : IsStarProjection q := he.one_sub
  have haq : a * q = 0 := by dsimp [q]; rw [mul_sub, mul_one, hae, sub_self]
  have htq : t * q = 0 := by dsimp [t]; rw [smul_mul_assoc, haq, smul_zero]
  have hfq : f * q = 0 := by
    have hqfq : q * f * q ≤ 0 := calc
      q * f * q ≤ q * (t + t) * q := by
        simpa only [hq.isSelfAdjoint.star_eq] using star_left_conjugate_le_conjugate hfle q
      _ = 0 := by rw [mul_assoc, add_mul, htq, add_zero, mul_zero]
    have hsq : star (f * q) * (f * q) = q * f * q := by
      rw [star_mul, hq.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc f f q, hf.isIdempotentElem.eq, ← mul_assoc]
    have hz : star (f * q) * (f * q) = 0 :=
      le_antisymm (hsq ▸ hqfq) (star_mul_self_nonneg _)
    have hnorm := congrArg norm hz
    rw [CStarRing.norm_star_mul_self, norm_zero, mul_eq_zero] at hnorm
    exact norm_eq_zero.mp (hnorm.elim id id)
  have hfe : f * e = f := by
    change f * (1 - e) = 0 at hfq
    rw [mul_sub, mul_one, sub_eq_zero] at hfq
    exact hfq.symm
  have hef : e * f = f := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congrArg star hfe
  have hscale : (‖a‖ / 2 : ℝ) • (t + t) = a := by
    rw [← two_smul ℝ t, smul_smul]
    have htwo : ‖a‖ / 2 * (2 : ℝ) = ‖a‖ := by ring
    rw [htwo, show t = ‖a‖⁻¹ • a from rfl, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hlev : (‖a‖ / 2 : ℝ) • f ≤ a := by
    have hh := smul_le_smul_of_nonneg_left hfle (div_nonneg hn.le zero_le_two)
    rwa [hscale] at hh
  refine ⟨f, hf, hfne, hef, hfe, ?_⟩
  simpa only [hf.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, hf.isIdempotentElem.eq]
    using star_left_conjugate_le_conjugate hlev f

/-- Off-diagonal vanishing on projections implies the right module
identity on projections, by applying it also to the complement. -/
theorem right_mul_projection_of_off_diagonal (R : A →L[ℂ] A)
    (h : ∀ (x e : A), IsStarProjection e → R (x * (1 - e)) * e = 0)
    (x e : A) (he : IsStarProjection e) : R (x * e) = R x * e := by
  have he' := h x (1 - e) he.one_sub
  rw [sub_sub_cancel, mul_sub, mul_one, sub_eq_zero] at he'
  have hsum : x * e + x * (1 - e) = x := by rw [← mul_add]; simp
  calc
    R (x * e) = R (x * e) * e := he'
    _ = R (x * e + x * (1 - e)) * e := by rw [map_add, add_mul, h x e he, add_zero]
    _ = R x * e := by rw [hsum]

/-- Norm approximation of the self-adjoint unit ball by finite real
linear combinations of projections extends the projection-module law
to all elements, using complex linearity on the self-adjoint parts. -/
theorem right_module_of_projection_step_approx (R : A →L[ℂ] A)
    (hproj : ∀ (x e : A), IsStarProjection e → R (x * e) = R x * e)
    (hApprox : ∀ a : A, IsSelfAdjoint a → ‖a‖ ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Type) (_ : Fintype I) (proj : I → A) (coeff : I → ℝ),
        (∀ i, IsStarProjection (proj i)) ∧ ‖a - ∑ i, coeff i • proj i‖ < ε) :
    ∀ x y : A, R (x * y) = R x * y := by
  let V : Submodule ℂ A := Submodule.span ℂ {p : A | IsStarProjection p}
  let W := V.topologicalClosure
  have hu (a : A) (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) : a ∈ W := by
    change a ∈ (W : Set A)
    rw [show W = V.topologicalClosure from rfl, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨I, hI, p, c, hp, hd⟩ := hApprox a ha hn ε hε
    let : Fintype I := hI
    refine ⟨∑ i, c i • p i, ?_, ?_⟩
    · change ∑ i, c i • p i ∈ V
      exact Submodule.sum_mem _ fun i _ => (V.restrictScalars ℝ).smul_mem (c i) (Submodule.subset_span (hp i))
    · simpa only [dist_eq_norm] using hd
  have hs (a : A) (ha : IsSelfAdjoint a) : a ∈ W := by
    let r := max 1 ‖a‖
    have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    let b : A := r⁻¹ • a
    have hbsa : IsSelfAdjoint b := by
      change star (r⁻¹ • a) = r⁻¹ • a
      rw [star_smul, ha.star_eq, star_trivial]
    have hb : ‖b‖ ≤ 1 := by
      rw [show b = r⁻¹ • a from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖a‖) (inv_nonneg.mpr hr.le)).trans_eq
        (inv_mul_cancel₀ hr.ne')
    have hba : r • b = a := by
      dsimp [b]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [← hba]
    exact (W.restrictScalars ℝ).smul_mem r (hu b hbsa hb)
  have hy (y : A) : y ∈ W := by
    rw [← realPart_add_I_smul_imaginaryPart y]
    exact W.add_mem (hs _ (realPart y).property)
      (W.smul_mem Complex.I (hs _ (imaginaryPart y).property))
  intro x y
  let L : A →L[ℂ] A :=
    R.comp (ContinuousLinearMap.mul ℂ A x) - ContinuousLinearMap.mul ℂ A (R x)
  have hV : V ≤ L.ker := Submodule.span_le.mpr fun p hp => by
    change R (x * p) - R x * p = 0
    rw [hproj x p hp, sub_self]
  have hW : W ≤ L.ker := Submodule.topologicalClosure_minimal _ hV L.isClosed_ker
  exact sub_eq_zero.mp (hW (hy y))

end Abstract
section RepresentedCut

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strictly positive compression inequality becomes the vector
lower bound on the image of the represented projection. -/
theorem norm_lower_on_represented_projection
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {f b : A} (hf : IsStarProjection f)
    {r : ℝ} (hr : 0 ≤ r) (h : r • f ≤ f * (star b * b) * f)
    (v : H) (hv : ρ f v = v) : Real.sqrt r * ‖v‖ ≤ ‖ρ b v‖ := by
  have hf' := hf.map ρ
  have hfstar : star (ρ f) = ρ f := hf'.isSelfAdjoint.star_eq
  let a := f * (star b * b) * f - r • f
  have ha : 0 ≤ a := sub_nonneg.mpr h
  obtain ⟨w, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have hpos : 0 ≤ (⟪ρ a v, v⟫_ℂ).re := by
    rw [hw, map_mul, map_star]
    have hp := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (ρ w) v
    change ‖ρ w v‖ ^ 2 = (⟪(star (ρ w) * ρ w) v, v⟫_ℂ).re at hp
    rw [← hp]
    exact sq_nonneg _
  have hleft : ⟪ρ (f * (star b * b) * f) v, v⟫_ℂ =
      ⟪(star (ρ b) * ρ b) v, v⟫_ℂ := by
    simp only [map_mul, map_star, mul_apply_eq_comp, hv]
    rw [← (ρ f).adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hfstar, hv]
  have hright : (⟪ρ (r • f) v, v⟫_ℂ).re = r * ‖v‖ ^ 2 := by
    have hsmul : ρ (r • f) = r • ρ f :=
      map_smul (ρ.restrictScalars ℝ).toAlgHom.toLinearMap r f
    rw [hsmul, smul_apply, hv,
      ← algebraMap_smul ℂ r v, RCLike.algebraMap_eq_ofReal, inner_smul_real_left,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change r * RCLike.re ⟪v, v⟫_ℂ = _
    rw [inner_self_eq_norm_sq]
  change 0 ≤ (⟪ρ (f * (star b * b) * f - r • f) v, v⟫_ℂ).re at hpos
  simp only [map_sub, sub_apply, inner_sub_left, Complex.sub_re, hleft, hright] at hpos
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hr]
  exact (sub_nonneg.mp hpos).trans_eq
    (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (ρ b) v).symm

/-- The spectral lower-bound cut, in the exact format needed by the
rectangular Hilbert-space stacking argument. -/
theorem exists_represented_spectral_cut
    (hsplit : ∀ a : A, 0 ≤ a → a ≤ 1 →
      ∃ p : A, IsStarProjection p ∧ 0 ≤ a + a - p ∧ a + a - p ≤ 1)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    {e b : A} (he : IsStarProjection e) (hb : b ≠ 0) (hbe : b * e = b) :
    ∃ (f : A) (c : ℝ), IsStarProjection f ∧ f ≠ 0 ∧ e * f = f ∧ f * e = f ∧
      0 < c ∧ ∀ v : H, ρ f v = v → c * ‖v‖ ≤ ‖ρ b v‖ := by
  have hb₀ := norm_pos_iff.mpr hb
  have ha : 0 < ‖star b * b‖ := by rw [CStarRing.norm_star_mul_self]; exact mul_pos hb₀ hb₀
  have hae : (star b * b) * e = star b * b := by rw [mul_assoc, hbe]
  obtain ⟨f, hf, hf0, hef, hfe, hl⟩ :=
    exists_lower_projection_of_effect_split hsplit he (star_mul_self_nonneg b)
      (norm_pos_iff.mp ha) hae
  exact ⟨f, Real.sqrt (‖star b * b‖ / 2), hf, hf0, hef, hfe,
    Real.sqrt_pos.mpr (half_pos ha),
    norm_lower_on_represented_projection ρ hf (half_pos ha).le hl⟩

end RepresentedCut


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "Op" => H →L[ℂ] H
section Blocks

variable {m n k : Type*} [Fintype n]

/-- The diagonal operator D(a) on a Hilbertian direct sum. -/
noncomputable def diagonalOp (n : Type*) (a : Op) :
    PiLp 2 (fun _ : n => H) →L[ℂ] PiLp 2 (fun _ : n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => a.comp (PiLp.proj 2 _ j))

omit [Fintype n] [CompleteSpace H] in
@[simp] theorem diagonalOp_apply (a : Op) (u : PiLp 2 (fun _ : n => H)) (j : n) :
    diagonalOp n a u j = a (u j) := rfl

omit [Fintype n] [CompleteSpace H] in
theorem diagonalOp_mul (a b : Op) :
    diagonalOp n a * diagonalOp n b = diagonalOp n (a * b) := by
  apply ContinuousLinearMap.ext
  intro u
  ext j
  rfl

omit [Fintype n] [CompleteSpace H] in
@[simp] theorem diagonalOp_zero : diagonalOp n (0 : Op) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  ext j
  rfl

omit [CompleteSpace H] in
theorem norm_diagonalOp_le (a : Op) : ‖diagonalOp n a‖ ≤ ‖a‖ := by
  refine (diagonalOp n a).opNorm_le_bound a.opNorm_nonneg fun u => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg a.opNorm_nonneg (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [diagonalOp_apply, mul_pow] using (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg a.opNorm_nonneg (norm_nonneg _))).mpr (a.le_opNorm (u i))

theorem isStarProjection_diagonalOp {a : Op} (ha : IsStarProjection a) :
    IsStarProjection (diagonalOp n a) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, diagonalOp_mul, ha.isIdempotentElem.eq]
  · change (diagonalOp n a).adjoint = diagonalOp n a
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
    simp only [PiLp.inner_apply, diagonalOp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ha.isSelfAdjoint.star_eq]

omit [Fintype n] [CompleteSpace H] in
theorem diagonalOp_ne_zero [Nonempty n] {a : Op} (ha : a ≠ 0) : diagonalOp n a ≠ 0 := by
  intro h
  apply ha
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨j⟩ := ‹Nonempty n›
  let u : PiLp 2 (fun _ : n => H) := WithLp.toLp 2 (fun _ => x)
  have he := congrArg (fun v : PiLp 2 (fun _ : n => H) => v j) (DFunLike.congr_fun h u)
  exact he

omit [CompleteSpace H] in
/-- Repetition preserves a uniform lower bound on a coordinatewise fixed
space, with the genuine Hilbertian norm. -/
theorem norm_diagonalOp_lower (A p : Op) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : H, p v = v → c * ‖v‖ ≤ ‖A v‖)
    (u : PiLp 2 (fun _ : n => H)) (hu : diagonalOp n p u = u) :
    c * ‖u‖ ≤ ‖diagonalOp n A u‖ := by
  apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hfix : p (u i) = u i := congrArg (fun v : PiLp 2 (fun _ : n => H) => v i) hu
  simpa only [diagonalOp_apply, mul_pow] using
    (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mpr (h (u i) hfix)

variable [Fintype m] [Fintype k]

omit [CompleteSpace H] in
/-- Vertical matrix concatenation is the Hilbert ℓ² stack after an isometry. -/
theorem rectangle_sum_rows (A : m → n → Op) (B : k → n → Op) :
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℂ) 2 (fun _ : m ⊕ k => H)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (rectangle (Sum.elim A B)) = OrthogonalStack.stack (rectangle A) (rectangle B) := by
  apply ContinuousLinearMap.ext
  intro u
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext i
    change rectangle (Sum.elim A B) u (.inl i) = rectangle A u i
    rw [rectangle_apply, rectangle_apply]
    rfl
  · ext i
    change rectangle (Sum.elim A B) u (.inr i) = rectangle B u i
    rw [rectangle_apply, rectangle_apply]
    rfl

omit [CompleteSpace H] in
/-- The ℓ² stack and its block-matrix realization have the same
compressed norm for any fixed right bounded operator. -/
theorem norm_rectangle_sum_rows_comp (A : m → n → Op) (B : k → n → Op)
    (q : PiLp 2 (fun _ : n => H) →L[ℂ] PiLp 2 (fun _ : n => H)) :
    ‖(rectangle (Sum.elim A B)).comp q‖ =
      ‖(OrthogonalStack.stack (rectangle A) (rectangle B)).comp q‖ := by
  rw [← rectangle_sum_rows, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

end Blocks

section ConcreteBlocks

variable {m n : Type} [Fintype m] [Fintype n]

/-- Realization of a finite matrix over the algebra on the genuine Hilbert ℓ² sums. -/
noncomputable def blockOperator (X : Matrix m n P) :
    PiLp 2 (fun _ : n => H) →L[ℂ] PiLp 2 (fun _ : m => H) :=
  rectangle fun i j => (X i j : Op)

/-- The matrix obtained by multiplying each entry on the right by f. -/
noncomputable def rightCut (X : Matrix m n P) (f : P) : Matrix m n P :=
  fun i j => X i j * f

omit [Fintype m] in
theorem blockOperator_rightCut (X : Matrix m n P) (f : P) :
    blockOperator M (rightCut M X f) = (blockOperator M X).comp (diagonalOp n (f : Op)) := by
  apply ContinuousLinearMap.ext
  intro u
  ext i
  simp only [blockOperator, rectangle_apply, ContinuousLinearMap.comp_apply, diagonalOp_apply,
    rightCut]
  rfl

variable [DecidableEq n]

theorem blockOperator_diagonal (a : P) :
    blockOperator M (Matrix.diagonal (fun _ : n => a)) = diagonalOp n (a : Op) := by
  apply ContinuousLinearMap.ext
  intro u
  ext i
  rw [blockOperator, rectangle_apply, diagonalOp_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq]
  · intro j _ hij
    rw [Matrix.diagonal_apply_ne (fun _ : n => a) (Ne.symm hij)]
    rfl
  · simp

end ConcreteBlocks

section Localized

/-- F_f uses every finite rectangular contraction and restricts only the output. -/
def FullTestValues (R : P →L[ℂ] P) (f : P) : Set ℝ :=
  {s | ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (_ : Nonempty n) (X : Matrix m n P),
    ‖blockOperator M X‖ ≤ 1 ∧
    s = ‖(blockOperator M (fun i j => R (X i j))).comp (diagonalOp n (f : Op))‖}

/-- G_f restricts the input before evaluating R and compresses the output too. -/
def CutTestValues (R : P →L[ℂ] P) (f : P) : Set ℝ :=
  {s | ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (_ : Nonempty n) (X : Matrix m n P),
    ‖blockOperator M X‖ ≤ 1 ∧
    s = ‖(blockOperator M (fun i j => R (X i j * f))).comp (diagonalOp n (f : Op))‖}

theorem cutTestValues_nonempty (R : P →L[ℂ] P) (f : P) :
    (CutTestValues M R f).Nonempty := by
  let X : Matrix Unit Unit P := fun _ _ => 0
  refine ⟨_, Unit, Unit, inferInstance, inferInstance, inferInstance, X, ?_, rfl⟩
  have hz : blockOperator M X = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    ext i
    simp [blockOperator, X]
  rw [hz]
  exact ContinuousLinearMap.opNorm_zero.le.trans zero_le_one

set_option maxHeartbeats 550000 in
/-- A nonzero off-diagonal block on a spectral subprojection forces a
uniform squared-norm gap for every cut test. The proof uses the
ordinary orthogonal ℓ² stack, not a sup norm on a product. -/
theorem energy_gap_of_supported_lower_bound (R : P →L[ℂ] P)
    {e f x : P} (he : IsStarProjection e) (hf : IsStarProjection f) (hf0 : f ≠ 0)
    (hef : e * f = f) (hfe : f * e = f) (hx : ‖x‖ ≤ 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hlower : ∀ v : H, (f : Op) v = v →
      c * ‖v‖ ≤ ‖((R (x * (1 - e)) * e : P) : Op) v‖)
    (hbd : BddAbove (FullTestValues M R f)) :
    ∀ s ∈ CutTestValues M R f, s ^ 2 + c ^ 2 ≤ (sSup (FullTestValues M R f)) ^ 2 := by
  rintro s ⟨m, n, hm, hn, hne, X, hX, rfl⟩
  let : Fintype m := hm
  let : Fintype n := hn
  let : Nonempty n := hne
  classical
  let q : P := 1 - e
  let pD := diagonalOp n (f : Op)
  let qD := diagonalOp n (q : Op)
  have heC : IsStarProjection (e : Op) := he.map M.toStarSubalgebra.subtype
  have hfC : IsStarProjection (f : Op) := hf.map M.toStarSubalgebra.subtype
  have hqC : IsStarProjection (q : Op) := heC.one_sub
  have hpD : IsStarProjection pD := isStarProjection_diagonalOp hfC
  have hqD : IsStarProjection qD := isStarProjection_diagonalOp hqC
  have horth : pD * qD = 0 := by
    change diagonalOp n (f : Op) * diagonalOp n (q : Op) = 0
    rw [diagonalOp_mul]
    have hprod : (f : Op) * (q : Op) = 0 := congrArg Subtype.val (by
      dsimp [q]; rw [mul_sub, mul_one, hfe, sub_self] : f * q = 0)
    rw [hprod, diagonalOp_zero]
  let top := rightCut M X f
  let bot : Matrix n n P := Matrix.diagonal (fun _ => x * q)
  let Y : Matrix (m ⊕ n) n P := Sum.elim top bot
  have htop : blockOperator M top = (blockOperator M X).comp pD :=
    blockOperator_rightCut M X f
  have hbot : blockOperator M bot = (diagonalOp n (x : Op)).comp qD := by
    dsimp only [bot, qD]
    rw [blockOperator_diagonal]
    change diagonalOp n ((x : Op) * (q : Op)) = _
    rw [← diagonalOp_mul]
    rfl
  have hlimtop : ‖blockOperator M top‖ ≤ 1 := by
    rw [htop]
    refine ((blockOperator M X).opNorm_comp_le pD).trans ?_
    have hpD1 : ‖pD‖ ≤ 1 := IsStarProjection.norm_le pD hpD
    simpa only [one_mul] using mul_le_mul hX hpD1 pD.opNorm_nonneg zero_le_one
  have hlimbot : ‖blockOperator M bot‖ ≤ 1 := by
    rw [hbot]
    refine ((diagonalOp n (x : Op)).opNorm_comp_le qD).trans ?_
    have hxD : ‖diagonalOp n (x : Op)‖ ≤ 1 := (norm_diagonalOp_le _).trans hx
    have hqD1 : ‖qD‖ ≤ 1 := IsStarProjection.norm_le qD hqD
    simpa only [one_mul] using mul_le_mul hxD hqD1 qD.opNorm_nonneg zero_le_one
  have htopSupp : (blockOperator M top).comp pD = blockOperator M top := by
    have hP2 : pD.comp pD = pD := hpD.isIdempotentElem.eq
    rw [htop, ContinuousLinearMap.comp_assoc, hP2]
  have hbotSupp : (blockOperator M bot).comp qD = blockOperator M bot := by
    have hQ2 : qD.comp qD = qD := hqD.isIdempotentElem.eq
    rw [hbot, ContinuousLinearMap.comp_assoc, hQ2]
  have hY : ‖blockOperator M Y‖ ≤ 1 := by
    have h := OrthogonalStack.norm_stack_le_one _ _ hlimtop hlimbot hpD hqD horth htopSupp hbotSupp
    have he := norm_rectangle_sum_rows_comp (fun i j => (top i j : Op))
      (fun i j => (bot i j : Op)) (ContinuousLinearMap.id ℂ _)
    simp only [ContinuousLinearMap.comp_id] at he
    have hY_entries : (fun i j => (Y i j : Op)) =
        Sum.elim (fun i j => (top i j : Op)) (fun i j => (bot i j : Op)) := by
      funext i j
      cases i <;> rfl
    change ‖rectangle (fun i j => (Y i j : Op))‖ ≤ 1
    rw [hY_entries, he]
    exact h
  let Rt : Matrix m n P := fun i j => R (top i j)
  let Rb : Matrix n n P := fun i j => R (bot i j)
  have hRb : Rb = Matrix.diagonal (fun _ => R (x * q)) := by
    apply Matrix.ext
    intro i j
    change R (Matrix.diagonal (fun _ : n => x * q) i j) =
      Matrix.diagonal (fun _ : n => R (x * q)) i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
  have hcomp : ‖(blockOperator M (fun i j => R (Y i j))).comp pD‖ =
      ‖(OrthogonalStack.stack (blockOperator M Rt) (blockOperator M Rb)).comp pD‖ := by
    have hY_entries : (fun i j => (R (Y i j) : Op)) =
        Sum.elim (fun i j => (Rt i j : Op)) (fun i j => (Rb i j : Op)) := by
      funext i j
      cases i <;> rfl
    change ‖(rectangle (fun i j => (R (Y i j) : Op))).comp pD‖ = _
    rw [hY_entries]
    exact norm_rectangle_sum_rows_comp (fun i j => (Rt i j : Op)) (fun i j => (Rb i j : Op)) pD
  have hcap : ‖(OrthogonalStack.stack (blockOperator M Rt) (blockOperator M Rb)).comp pD‖ ≤
      sSup (FullTestValues M R f) := by
    rw [← hcomp]
    exact le_csSup hbd ⟨m ⊕ n, n, inferInstance, inferInstance, inferInstance, Y, hY, rfl⟩
  have hlowD : ∀ u, pD u = u → c * ‖u‖ ≤ ‖blockOperator M Rb u‖ := by
    rw [hRb, blockOperator_diagonal]
    apply norm_diagonalOp_lower _ _ hc
    intro v hv
    have he_v : (e : Op) v = v := by
      have h := DFunLike.congr_fun (congrArg Subtype.val hef) v
      change (e : Op) ((f : Op) v) = (f : Op) v at h
      rwa [hv] at h
    have hh := hlower v hv
    change c * ‖v‖ ≤ ‖(R (x * q) : Op) ((e : Op) v)‖ at hh
    rwa [he_v] at hh
  have hpD0 : pD ≠ 0 := diagonalOp_ne_zero (fun h => hf0 (Subtype.ext h))
  have hlowerStack := OrthogonalStack.norm_stack_comp_sq_ge
    (blockOperator M Rt) (blockOperator M Rb) hpD hpD0 hc hlowD
  have h0 := ((OrthogonalStack.stack (blockOperator M Rt) (blockOperator M Rb)).comp pD).opNorm_nonneg
  exact hlowerStack.trans ((sq_le_sq₀ h0 (h0.trans hcap)).mpr hcap)

set_option maxHeartbeats 400000 in
/-- If the localized suprema coincide, any strictly positive uniform
lower bound on a nonzero spectral subprojection is impossible. -/
theorem not_supported_lower_bound_of_sup_eq (R : P →L[ℂ] P)
    {e f x : P} (he : IsStarProjection e) (hf : IsStarProjection f) (hf0 : f ≠ 0)
    (hef : e * f = f) (hfe : f * e = f) (hx : ‖x‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ v : H, (f : Op) v = v →
      c * ‖v‖ ≤ ‖((R (x * (1 - e)) * e : P) : Op) v‖)
    (hbd : BddAbove (FullTestValues M R f))
    (heq : sSup (FullTestValues M R f) = sSup (CutTestValues M R f)) : False := by
  let k : ℝ := sSup (FullTestValues M R f)
  have hgap := energy_gap_of_supported_lower_bound M R he hf hf0 hef hfe hx hc.le hlower hbd
  obtain ⟨s, hs⟩ := cutTestValues_nonempty M R f
  have hs_pos {t : ℝ} (ht : t ∈ CutTestValues M R f) : 0 ≤ t := by
    obtain ⟨m, n, _, _, _, X, _, rfl⟩ := ht
    exact ((blockOperator M (fun i j => R (X i j * f))).comp (diagonalOp n (f : Op))).opNorm_nonneg
  have hd : 0 ≤ k ^ 2 - c ^ 2 := by
    have h := hgap s hs
    nlinarith [sq_nonneg s]
  have hk : 0 ≤ k := by
    have hz : (0 : ℝ) ∈ FullTestValues M R f := by
      let X : Matrix Unit Unit P := fun _ _ => 0
      have hX : blockOperator M X = 0 := by
        apply ContinuousLinearMap.ext
        intro u; ext i; simp [blockOperator, X]
      refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, X, ?_, ?_⟩
      · rw [hX]
        exact ContinuousLinearMap.opNorm_zero.le.trans zero_le_one
      · change 0 = ‖(blockOperator M (fun (i j : Unit) => R (X i j))).comp _‖
        simp [X, hX]
    exact le_csSup hbd hz
  have hupper : ∀ t ∈ CutTestValues M R f, t ≤ Real.sqrt (k ^ 2 - c ^ 2) := by
    intro t ht
    apply (sq_le_sq₀ (hs_pos ht) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hd]
    have h := hgap t ht
    linarith
  have hfSup : k ≤ Real.sqrt (k ^ 2 - c ^ 2) := by
    exact heq.le.trans (csSup_le ⟨s, hs⟩ hupper)
  have hc_le := (sq_le_sq₀ hk (Real.sqrt_nonneg _)).mpr hfSup
  rw [Real.sq_sqrt hd] at hc_le
  nlinarith [sq_pos_of_pos hc]

end Localized

section Modularity

/-- The abstract spectral-cut input for the norm identity argument.
It is furnished by `exists_represented_spectral_cut` once the
standard binary cut is available in the concrete range. -/
def HasSpectralLowerCut : Prop :=
  ∀ {e b : P}, IsStarProjection e → b ≠ 0 → b * e = b →
    ∃ (f : P) (c : ℝ), IsStarProjection f ∧ f ≠ 0 ∧ e * f = f ∧ f * e = f ∧
      0 < c ∧ ∀ v : H, (f : Op) v = v → c * ‖v‖ ≤ ‖(b : Op) v‖

/-- Uniform rectangular boundedness supplies the ordinary boundedness
of every localized full-test value set. -/
theorem fullTestValues_bddAbove_of_rectangular_bound (R : P →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hcb : ∀ (m n : Type) [Fintype m] [Fintype n] (X : Matrix m n P),
      ‖blockOperator M ((fun i j => R (X i j)) : Matrix m n P)‖ ≤ C * ‖blockOperator M X‖)
    {f : P} (hf : IsStarProjection f) : BddAbove (FullTestValues M R f) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨m, n, hm, hn, _, X, hX, rfl⟩
  let : Fintype m := hm
  let : Fintype n := hn
  let Q := diagonalOp n (f : Op)
  let B := blockOperator M (fun i j => R (X i j))
  have hQp : IsStarProjection Q := isStarProjection_diagonalOp (hf.map M.toStarSubalgebra.subtype)
  have hB : ‖B‖ ≤ C := (hcb m n X).trans <|
    (mul_le_mul_of_nonneg_left hX hC).trans_eq (mul_one _)
  have hQ : ‖Q‖ ≤ 1 := IsStarProjection.norm_le Q hQp
  exact (B.opNorm_comp_le Q).trans <|
    (mul_le_mul hB hQ Q.opNorm_nonneg hC).trans_eq (mul_one _)

/-- Equality of the localized suprema eliminates all off-diagonal
terms of the form R(x(1−e))e, with no norm bound imposed on x. -/
theorem off_diagonal_zero_of_localized_sup_eq (R : P →L[ℂ] P)
    (hcut : HasSpectralLowerCut M)
    (hbd : ∀ f : P, IsStarProjection f → BddAbove (FullTestValues M R f))
    (heq : ∀ f : P, IsStarProjection f →
      sSup (FullTestValues M R f) = sSup (CutTestValues M R f))
    (x e : P) (he : IsStarProjection e) :
    R (x * (1 - e)) * e = 0 := by
  have hcontractions (a : P) (ha : ‖a‖ ≤ 1) : R (a * (1 - e)) * e = 0 := by
    by_contra hb
    let b := R (a * (1 - e)) * e
    have hbe : b * e = b := by dsimp [b]; rw [mul_assoc, he.isIdempotentElem.eq]
    obtain ⟨f, c, hf, hf0, hef, hfe, hc, hlower⟩ := hcut he hb hbe
    exact not_supported_lower_bound_of_sup_eq M R he hf hf0 hef hfe ha hc hlower
      (hbd f hf) (heq f hf)
  let r := max 1 ‖x‖
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  let a : P := r⁻¹ • x
  have ha : ‖a‖ ≤ 1 := by
    rw [show a = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖x‖) (inv_nonneg.mpr hr.le)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  have hax : r • a = x := by dsimp [a]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hsmul : R (r • (a * (1 - e))) = r • R (a * (1 - e)) :=
    map_smul (R.restrictScalars ℝ) r (a * (1 - e))
  rw [← hax, smul_mul_assoc, hsmul, smul_mul_assoc, hcontractions a ha, smul_zero]

/-- The limiting operator is right modular on every projection when
the localized norm identity and its spectral cut input hold. -/
theorem right_mul_projection_of_localized_sup_eq (R : P →L[ℂ] P)
    (hcut : HasSpectralLowerCut M)
    (hbd : ∀ f : P, IsStarProjection f → BddAbove (FullTestValues M R f))
    (heq : ∀ f : P, IsStarProjection f →
      sSup (FullTestValues M R f) = sSup (CutTestValues M R f))
    (x e : P) (he : IsStarProjection e) :
    R (x * e) = R x * e := by
  have he' := off_diagonal_zero_of_localized_sup_eq M R hcut hbd heq x (1 - e) he.one_sub
  rw [sub_sub_cancel, mul_sub, mul_one, sub_eq_zero] at he'
  have hsum : x * e + x * (1 - e) = x := by rw [← mul_add]; simp
  calc
    R (x * e) = R (x * e) * e := he'
    _ = R (x * e + x * (1 - e)) * e := by
      rw [map_add, add_mul, off_diagonal_zero_of_localized_sup_eq M R hcut hbd heq x e he, add_zero]
    _ = R x * e := by rw [hsum]

end Modularity

/- The two witnesses in the abstract lemmas are supplied by the existing
concrete dyadic spectral cut and finite self-adjoint step approximants. -/

/-- The concrete von Neumann algebra supplies the spectral lower cut
using a single application of the dyadic projection-splitting theorem. -/
theorem concrete_hasSpectralLowerCut : HasSpectralLowerCut M := by
  intro e b he hb hbe
  have hs (a : P) (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
      ∃ p : P, IsStarProjection p ∧ 0 ≤ a + a - p ∧ a + a - p ≤ 1 := by
    obtain ⟨p, hp, _, hp₀, hp₁⟩ := Candidate2Spectral.effect_split M a h₀ h₁
    exact ⟨p, hp, hp₀, hp₁⟩
  exact exists_represented_spectral_cut hs M.toStarSubalgebra.subtype he hb hbe

/-- A concrete map with the localized norm identity on every projection
is a right module map on the entire algebra. Rectangular norm
boundedness is expressed by boundedness of the full test value sets. -/
theorem right_module_of_localized_sup_eq (R : P →L[ℂ] P)
    (hbd : ∀ f : P, IsStarProjection f → BddAbove (FullTestValues M R f))
    (heq : ∀ f : P, IsStarProjection f →
      sSup (FullTestValues M R f) = sSup (CutTestValues M R f)) :
    ∀ x y : P, R (x * y) = R x * y := by
  refine right_module_of_projection_step_approx R
    (right_mul_projection_of_localized_sup_eq M R (concrete_hasSpectralLowerCut M) hbd heq) ?_
  intro a ha hn ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨I, hI, d, _, hd⟩ := Candidate2Steps.selfAdjoint_contraction_step_approx M k a ha hn
  let : Fintype I := hI
  refine ⟨I, hI, d.proj, d.centeredCoeff, d.projection, ?_⟩
  change ‖a - d.centeredValue‖ < ε
  exact hd.trans_lt (by linarith)

/-- In particular, the modular map is left multiplication by its value at one. -/
theorem eq_leftMul_of_localized_sup_eq (R : P →L[ℂ] P)
    (hbd : ∀ f : P, IsStarProjection f → BddAbove (FullTestValues M R f))
    (heq : ∀ f : P, IsStarProjection f →
      sSup (FullTestValues M R f) = sSup (CutTestValues M R f))
    (y : P) : R y = R 1 * y := by
  simpa only [one_mul] using right_module_of_localized_sup_eq M R hbd heq 1 y

/-- For a completely bounded concrete map, only the localized
supremum equality remains in the right-module conclusion. -/
theorem right_module_of_rectangular_bound_and_localized_sup_eq
    (R : P →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hcb : ∀ (m n : Type) [Fintype m] [Fintype n] (X : Matrix m n P),
      ‖blockOperator M ((fun i j => R (X i j)) : Matrix m n P)‖ ≤ C * ‖blockOperator M X‖)
    (heq : ∀ f : P, IsStarProjection f →
      sSup (FullTestValues M R f) = sSup (CutTestValues M R f)) :
    ∀ x y : P, R (x * y) = R x * y :=
  right_module_of_localized_sup_eq M R
    (fun _ hf => fullTestValues_bddAbove_of_rectangular_bound M R hC hcb hf) heq

end ExpectationGap.LocalizedRightModularity
