import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# A state centralizer and the bounded relative GNS map

If k is selfadjoint and φ(k ·) is positive for a faithful positive φ,
the negative part test proves k≥0. Hermiticity then puts k in the
centralizer of φ. Its closed star subalgebra contains the square
root of ‖k‖1−k, which yields domination by ‖k‖φ without a trace
identity. This supplies an actual bounded map of completed GNS spaces.
-/

open scoped ComplexOrder CStarAlgebra

namespace ExpectationGap.StateCentralizerDominance

noncomputable section

section Centralizer

variable {P : Type*} [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]

/-- The centralizer of a positive bounded functional, not the center of P. -/
def stateCentralizer (φ : P →P[ℂ] ℂ) : StarSubalgebra ℂ P where
  carrier := {a | ∀ x, φ (a * x) = φ (x * a)}
  zero_mem' := fun x => by rw [zero_mul, mul_zero]
  one_mem' := fun x => by rw [one_mul, mul_one]
  add_mem' := by
    intro a b ha hb x
    simp only [add_mul, mul_add, map_add, ha x, hb x]
  mul_mem' := by
    intro a b ha hb x
    have ha' : ∀ y, φ (a * y) = φ (y * a) := ha
    have hb' : ∀ y, φ (b * y) = φ (y * b) := hb
    calc
      _ = φ (a * (b * x)) := by rw [mul_assoc]
      _ = φ ((b * x) * a) := ha' _
      _ = φ (b * (x * a)) := by rw [mul_assoc]
      _ = φ ((x * a) * b) := hb' _
      _ = _ := by rw [mul_assoc]
  algebraMap_mem' := fun r x => congrArg φ (Algebra.commutes r x)
  star_mem' := by
    intro a ha x
    have h : φ (a * star x) = φ (star x * a) := ha _
    simpa only [← map_star φ, star_mul, star_star] using (congrArg star h).symm

theorem isClosed_stateCentralizer (φ : P →P[ℂ] ℂ) :
    IsClosed (stateCentralizer φ : Set P) := by
  have he : (stateCentralizer φ : Set P) = ⋂ x : P, {a : P | φ (a * x) = φ (x * a)} := by
    ext a
    change (∀ x : P, φ (a * x) = φ (x * a)) ↔
      a ∈ ⋂ x : P, {b : P | φ (b * x) = φ (x * b)}
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq
    (φ.continuous.comp (continuous_id.mul continuous_const))
    (φ.continuous.comp (continuous_const.mul continuous_id))

/-- Positive centralizer elements have their positive square roots in
the same closed star subalgebra. -/
theorem sqrt_mem_stateCentralizer (φ : P →P[ℂ] ℂ) {a : P}
    (ha : a ∈ stateCentralizer φ) (ha0 : 0 ≤ a) :
    CFC.sqrt a ∈ stateCentralizer φ := by
  let B := stateCentralizer φ
  let _ : IsClosed (B : Set P) := isClosed_stateCentralizer φ
  let b : B := ⟨a, ha⟩
  have hsa := IsSelfAdjoint.of_nonneg ha0
  have hsb : IsSelfAdjoint b := Subtype.ext hsa.star_eq
  have he : B.subtype (cfc Real.sqrt b) = CFC.sqrt a := by
    rw [CFC.sqrt_eq_real_sqrt _ ha0, cfcₙ_eq_cfc]
    exact B.subtype.map_cfc Real.sqrt b Real.continuous_sqrt.continuousOn continuous_subtype_val hsb hsa
  rw [← he]
  exact (cfc Real.sqrt b).property

/-- Positivity of a functional with a left density. -/
def leftDensity (φ : P →P[ℂ] ℂ) (k : P) (hk : ∀ x, 0 ≤ x → 0 ≤ φ (k * x)) :
    P →ₚ[ℂ] ℂ where
  toLinearMap := φ.toLinearMap.comp ((ContinuousLinearMap.mul ℂ P) k).toLinearMap
  monotone' := by
    intro x y h
    change φ (k * x) ≤ φ (k * y)
    have he := hk (y - x) (sub_nonneg.mpr h)
    rwa [mul_sub, map_sub, sub_nonneg] at he

/-- Hermiticity of the weighted functional puts its selfadjoint density
in the state centralizer. -/
theorem mem_stateCentralizer_of_leftDensity (φ : P →P[ℂ] ℂ) (k : P)
    (hsa : IsSelfAdjoint k) (hk : ∀ x, 0 ≤ x → 0 ≤ φ (k * x)) :
    k ∈ stateCentralizer φ := by
  intro a
  have h₁ : φ (k * star a) = star (φ (k * a)) := map_star (leftDensity φ k hk) a
  have h₂ : φ (k * star a) = star (φ (a * k)) := by
    rw [← map_star φ, star_mul, hsa.star_eq]
  exact star_injective (h₁.symm.trans h₂)

/-- Positivity of a faithful slice detects the sign of its selfadjoint
left density. -/
theorem nonneg_of_leftDensity (φ : P →P[ℂ] ℂ)
    (hFaithful : ∀ x, 0 ≤ x → φ x = 0 → x = 0) {k : P} (hsa : IsSelfAdjoint k)
    (hk : ∀ x, 0 ≤ x → 0 ≤ φ (k * x)) : 0 ≤ k := by
  let b := k⁻
  have hb : 0 ≤ b := CFC.negPart_nonneg _
  have hp : k * b = -(b * b) := by
    nth_rw 1 [← CFC.posPart_sub_negPart k hsa]
    rw [sub_mul, CFC.posPart_mul_negPart, zero_sub]
  have hbStar := (IsSelfAdjoint.of_nonneg hb).star_eq
  have hbb : 0 ≤ b * b := by simpa only [hbStar] using star_mul_self_nonneg b
  have he := hk b hb
  rw [hp, map_neg, neg_nonneg] at he
  have hz := hFaithful _ hbb (le_antisymm he (φ.map_nonneg hbb))
  have hz' : b = 0 := star_mul_self_eq_zero.mp (by simpa only [hbStar] using hz)
  exact (CFC.negPart_eq_zero_iff k hsa).mp hz'

/-- Domination by ‖k‖φ on positives. The only cyclic movement uses
membership in the state centralizer. -/
theorem leftDensity_le_norm (φ : P →P[ℂ] ℂ) {k : P} (h0 : 0 ≤ k)
    (hk : k ∈ stateCentralizer φ) {x : P} (hx : 0 ≤ x) :
    φ (k * x) ≤ (‖k‖ : ℂ) * φ x := by
  let d := (algebraMap ℝ P ‖k‖) - k
  have hd : 0 ≤ d := sub_nonneg.mpr ((IsSelfAdjoint.of_nonneg h0).le_algebraMap_norm_self _)
  have hdc : d ∈ stateCentralizer φ := (stateCentralizer φ).sub_mem
    (fun z => congrArg φ (Algebra.commutes ‖k‖ z)) hk
  let w := CFC.sqrt d
  have hw : w ∈ stateCentralizer φ := sqrt_mem_stateCentralizer φ hdc hd
  have hws : star w = w := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg d)).star_eq
  have hs : w * w = d := CFC.sqrt_mul_sqrt_self d hd
  have hpos : 0 ≤ φ (d * x) := by
    rw [← hs, mul_assoc, hw (w * x)]
    exact φ.map_nonneg (by simpa only [hws] using star_left_conjugate_nonneg hx w)
  have hm : φ ((algebraMap ℝ P ‖k‖) * x) = (‖k‖ : ℂ) * φ x := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ P]
    change φ ((algebraMap ℂ P (‖k‖ : ℂ)) * x) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
    exact smul_eq_mul _ _
  dsimp only [d] at hpos
  rwa [sub_mul, map_sub, hm, sub_nonneg] at hpos

end Centralizer

section Comparison

open UniformSpace

variable {P A : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [PartialOrder P] [StarOrderedRing P] [PartialOrder A] [StarOrderedRing A]

/-- Bound on the source cyclic orbit of a represented inclusion. -/
theorem preComparison_norm_le (φ : P →ₚ[ℂ] ℂ) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ a, 0 ≤ a → ρ (j a) ≤ (C : ℂ) * φ a) (x : φ.PreGNS) :
    ‖ρ.toPreGNS (j (φ.ofPreGNS x))‖ ≤ Real.sqrt C * ‖x‖ := by
  rw [ρ.preGNS_norm_def, φ.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    ← map_star, ← map_mul, ← Real.sqrt_mul hC]
  apply Real.sqrt_le_sqrt
  have h := (Complex.le_def.mp (hdom _ (star_mul_self_nonneg (φ.ofPreGNS x)))).1
  simpa only [Complex.re_ofReal_mul] using h

/-- The bounded map on the pre-GNS spaces associated with j. -/
def preComparison (φ : P →ₚ[ℂ] ℂ) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ a, 0 ≤ a → ρ (j a) ≤ (C : ℂ) * φ a) :
    φ.PreGNS →L[ℂ] ρ.PreGNS :=
  (ρ.toPreGNS.toLinearMap.comp (j.toAlgHom.toLinearMap.comp φ.ofPreGNS.toLinearMap)).mkContinuous
    (Real.sqrt C) (preComparison_norm_le φ ρ j hC hdom)

/-- The actual bounded operator on the two completed GNS spaces. -/
def comparison (φ : P →ₚ[ℂ] ℂ) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ a, 0 ≤ a → ρ (j a) ≤ (C : ℂ) * φ a) : φ.GNS →L[ℂ] ρ.GNS :=
  (preComparison φ ρ j hC hdom).completion

theorem comparison_apply_cyclic (φ : P →ₚ[ℂ] ℂ) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ a, 0 ≤ a → ρ (j a) ≤ (C : ℂ) * φ a) (p : P) :
    comparison φ ρ j hC hdom (φ.toPreGNS p : φ.GNS) = (ρ.toPreGNS (j p) : ρ.GNS) :=
  ContinuousLinearMap.completion_apply_coe (preComparison φ ρ j hC hdom) _

theorem norm_comparison_le (φ : P →ₚ[ℂ] ℂ) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ a, 0 ≤ a → ρ (j a) ≤ (C : ℂ) * φ a) :
    ‖comparison φ ρ j hC hdom‖ ≤ Real.sqrt C := by
  refine (comparison φ ρ j hC hdom).opNorm_le_bound (Real.sqrt_nonneg C) fun z => ?_
  induction z using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih x =>
    rw [comparison, ContinuousLinearMap.completion_apply_coe]
    change ‖(ρ.toPreGNS (j (φ.ofPreGNS x)) : ρ.GNS)‖ ≤ Real.sqrt C * ‖(x : φ.GNS)‖
    simpa only [Completion.norm_coe] using preComparison_norm_le φ ρ j hC hdom x

omit [StarOrderedRing P] [StarOrderedRing A] in
/-- In the unital support corner, the scalar polar identity identifies
the relative density as the single element S(s). -/
theorem density_eq_of_polar_in_support (φ : P →P[ℂ] ℂ) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P) (s : A) (hs : s * s = 1)
    (hR : ∀ x p, S (x * j p) = S x * p)
    (hPolar : ∀ x, φ (S x) = ρ (s * x)) (p : P) :
    ρ (j p) = φ (S s * p) := by
  calc
    _ = ρ (s * (s * j p)) := by rw [← mul_assoc, hs, one_mul]
    _ = φ (S (s * j p)) := (hPolar _).symm
    _ = _ := by rw [hR]

/-- A normality or trace assumption is not needed for the bounded
relative GNS map once the support-corner polar identity is supplied. -/
theorem exists_bounded_GNS_map_of_supported_polar (φ : P →P[ℂ] ℂ)
    (hFaithful : ∀ x, 0 ≤ x → φ x = 0 → x = 0) (ρ : A →ₚ[ℂ] ℂ)
    (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P) (s : A) (hs : s * s = 1)
    (hsStar : IsSelfAdjoint s) (hStar : ∀ x, S (star x) = star (S x))
    (hR : ∀ x p, S (x * j p) = S x * p)
    (hPolar : ∀ x, φ (S x) = ρ (s * x)) :
    ∃ W : φ.toPositiveLinearMap.GNS →L[ℂ] ρ.GNS,
      (∀ p : P, W (φ.toPositiveLinearMap.toPreGNS p : φ.toPositiveLinearMap.GNS) =
        (ρ.toPreGNS (j p) : ρ.GNS)) ∧ ‖W‖ ≤ Real.sqrt ‖S s‖ := by
  have hK : IsSelfAdjoint (S s) := by
    change star (S s) = S s
    rw [← hStar, hsStar.star_eq]
  have hp : ∀ x : P, 0 ≤ x → 0 ≤ φ (S s * x) := by
    intro x hx
    rw [← density_eq_of_polar_in_support φ ρ j S s hs hR hPolar]
    exact ρ.map_nonneg (map_nonneg j hx)
  have hc := mem_stateCentralizer_of_leftDensity φ (S s) hK hp
  have hk := nonneg_of_leftDensity φ hFaithful hK hp
  have hdom : ∀ x : P, 0 ≤ x → ρ (j x) ≤ (‖S s‖ : ℂ) * φ.toPositiveLinearMap x := by
    intro x hx
    rw [density_eq_of_polar_in_support φ ρ j S s hs hR hPolar]
    exact leftDensity_le_norm φ hk hc hx
  exact ⟨comparison φ.toPositiveLinearMap ρ j (norm_nonneg _) hdom,
    comparison_apply_cyclic φ.toPositiveLinearMap ρ j (norm_nonneg _) hdom,
    norm_comparison_le φ.toPositiveLinearMap ρ j (norm_nonneg _) hdom⟩

end Comparison

end
end ExpectationGap.StateCentralizerDominance
