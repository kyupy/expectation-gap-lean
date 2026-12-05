import TwoSidedUniversalAverage
import NormalizeNormalExpectation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# From compatible scalar signs to positive bimodule pieces and central caps

The modular assertion that scalar sign projections commute with the
included algebra, and global compatibility of the projections, are
explicit hypotheses. Faithful scalar cutdowns then give positive
range-valued compressions. The signed projection difference gives
their joint unit cap without a decomposition theorem for CB maps.
-/

open scoped CStarAlgebra ComplexOrder Topology

namespace ExpectationGap.SignedBimoduleCentralCap
open TwoSidedUniversalAverage Candidate2Normalize

noncomputable section

section Faithful

variable {P I : Type*} [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]

/-- A family detects zero among positive elements of the range. -/
def JointlyFaithful (φ : I → P →ₚ[ℂ] ℂ) : Prop :=
  ∀ a : P, 0 ≤ a → (∀ i, φ i a = 0) → a = 0

/-- Faithful scalar cutdowns detect positivity of selfadjoint elements.
The negative part itself suffices as the cutdown. -/
theorem nonneg_of_faithful_cutdowns (φ : I → P →ₚ[ℂ] ℂ)
    (hφ : JointlyFaithful φ) {a : P} (ha : IsSelfAdjoint a)
    (htest : ∀ i b, 0 ≤ φ i (star b * a * b)) : 0 ≤ a := by
  let b := a⁻
  have hb : 0 ≤ b := CFC.negPart_nonneg a
  have hbs : star b = b := (IsSelfAdjoint.of_nonneg hb).star_eq
  have hcut : star b * a * b = -(b ^ 3) := by
    rw [hbs]
    nth_rw 1 [← CFC.posPart_sub_negPart a ha]
    change b * (a⁺ - a⁻) * b = -(b ^ 3)
    have hzero : b * a⁺ = 0 := CFC.negPart_mul_posPart a
    rw [mul_sub, hzero, zero_sub, neg_mul, pow_succ, pow_two]
  have h3 : 0 ≤ b ^ 3 := by
    simpa only [hbs, pow_succ, pow_zero, one_mul] using star_left_conjugate_nonneg hb b
  have hz3 : b ^ 3 = 0 := hφ _ h3 fun i => by
    have hi := htest i b
    rw [hcut, map_neg, neg_nonneg] at hi
    exact le_antisymm hi ((φ i).map_nonneg h3)
  have hz4 : b ^ 4 = 0 := by rw [pow_succ, hz3, zero_mul]
  have h2 : b ^ 2 = 0 := star_mul_self_eq_zero.mp (by
    rw [star_pow, hbs, ← pow_two, ← pow_mul]
    exact hz4)
  have hzero : b = 0 := star_mul_self_eq_zero.mp (by simpa only [hbs, ← pow_two] using h2)
  exact (CFC.negPart_eq_zero_iff a ha).mp hzero

end Faithful

section Algebra

variable {P A I : Type*} [CStarAlgebra P] [CStarAlgebra A]

/-- The pair supplied by relative sign commutation and coherence. -/
structure RelativeSigns (j : P →⋆ₐ[ℂ] A) where
  plus : A
  minus : A
  plusProjection : IsStarProjection plus
  minusProjection : IsStarProjection minus
  orthogonal : plus * minus = 0
  plusCommute : ∀ p : P, Commute plus (j p)
  minusCommute : ∀ p : P, Commute minus (j p)

/-- The actual compressed map x↦S(e x e). -/
def compress (S : A →L[ℂ] P) (e : A) : A →L[ℂ] P :=
  S.comp (((ContinuousLinearMap.mul ℂ A).flip e).comp (ContinuousLinearMap.mul ℂ A e))

@[simp] theorem compress_apply (S : A →L[ℂ] P) (e x : A) : compress S e x = S (e * x * e) := rfl

theorem compress_map_star {S : A →L[ℂ] P} {e : A}
    (hS : ∀ x, S (star x) = star (S x)) (he : IsSelfAdjoint e) (x : A) :
    compress S e (star x) = star (compress S e x) := by
  simp only [compress_apply, ← hS, star_mul, he.star_eq, mul_assoc]

theorem compress_left {S : A →L[ℂ] P} {j : P →⋆ₐ[ℂ] A} {e : A}
    (hS : LeftModuleMap j S) (he : ∀ p, Commute e (j p)) : LeftModuleMap j (compress S e) := by
  intro p x
  simp only [compress_apply]
  rw [← mul_assoc e (j p) x, (he p).eq, mul_assoc (j p) e x, mul_assoc, hS p _]

theorem compress_right {S : A →L[ℂ] P} {j : P →⋆ₐ[ℂ] A} {e : A}
    (hS : RightModuleMap j S) (he : ∀ p, Commute e (j p)) : RightModuleMap j (compress S e) := by
  intro x p
  have hh : e * (x * j p) * e = (e * x * e) * j p := by
    simp only [mul_assoc]
    rw [← (he p).eq]
  simp only [compress_apply, hh, hS (e * x * e) p]

variable {j : P →⋆ₐ[ℂ] A}

/-- The positive-sign compression. -/
def RelativeSigns.positivePiece (d : RelativeSigns j) (S : A →L[ℂ] P) : A →L[ℂ] P :=
  compress S d.plus

/-- The opposite of the negative-sign compression. -/
def RelativeSigns.negativePiece (d : RelativeSigns j) (S : A →L[ℂ] P) : A →L[ℂ] P :=
  -compress S d.minus

theorem RelativeSigns.positivePiece_left (d : RelativeSigns j) {S : A →L[ℂ] P}
    (hL : LeftModuleMap j S) : LeftModuleMap j (d.positivePiece S) :=
  compress_left hL d.plusCommute

theorem RelativeSigns.positivePiece_right (d : RelativeSigns j) {S : A →L[ℂ] P}
    (hR : RightModuleMap j S) : RightModuleMap j (d.positivePiece S) :=
  compress_right hR d.plusCommute

theorem RelativeSigns.negativePiece_left (d : RelativeSigns j) {S : A →L[ℂ] P}
    (hL : LeftModuleMap j S) : LeftModuleMap j (d.negativePiece S) := by
  intro p x
  simp only [RelativeSigns.negativePiece, neg_apply, compress_left hL d.minusCommute p x, mul_neg]

theorem RelativeSigns.negativePiece_right (d : RelativeSigns j) {S : A →L[ℂ] P}
    (hR : RightModuleMap j S) : RightModuleMap j (d.negativePiece S) := by
  intro x p
  simp only [RelativeSigns.negativePiece, neg_apply, compress_right hR d.minusCommute x p, neg_mul]

end Algebra

section Compatibility

variable {P A I : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [PartialOrder P] [StarOrderedRing P] [PartialOrder A] [StarOrderedRing A]
variable {j : P →⋆ₐ[ℂ] A}

/-- Scalar Jordan data for a fixed coherent pair of sign projections.
A faithful single slice suffices, or one may use a jointly faithful family. -/
def RelativeSigns.ScalarCompatible (d : RelativeSigns j) (φ : I → P →ₚ[ℂ] ℂ)
    (S : A →L[ℂ] P) : Prop :=
  (∀ i x, 0 ≤ x → 0 ≤ φ i (d.positivePiece S x)) ∧
  (∀ i x, 0 ≤ x → 0 ≤ φ i (d.negativePiece S x)) ∧
  ∀ i x, φ i (S x) = φ i (d.positivePiece S x) - φ i (d.negativePiece S x)

theorem positive_of_scalarSlices (φ : I → P →ₚ[ℂ] ℂ) (hφ : JointlyFaithful φ)
    {T : A →L[ℂ] P} (hL : LeftModuleMap j T) (hR : RightModuleMap j T)
    (hStar : ∀ x, T (star x) = star (T x))
    (hT : ∀ i x, 0 ≤ x → 0 ≤ φ i (T x)) :
    ∀ x, 0 ≤ x → 0 ≤ T x := by
  intro x hx
  have hSA : IsSelfAdjoint (T x) := by
    change star (T x) = T x
    rw [← hStar, (IsSelfAdjoint.of_nonneg hx).star_eq]
  apply nonneg_of_faithful_cutdowns φ hφ hSA
  intro i b
  have hc := hT i (star (j b) * x * j b) (star_left_conjugate_nonneg hx (j b))
  rwa [← map_star, hR _ b, hL (star b) x] at hc

omit [PartialOrder A] [StarOrderedRing A] in
theorem scalarSlices_separate_rightModule (φ : I → P →ₚ[ℂ] ℂ) (hφ : JointlyFaithful φ)
    {T : A →L[ℂ] P} (hR : RightModuleMap j T) (hzero : ∀ i x, φ i (T x) = 0) :
    T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hz : T x * star (T x) = 0 := hφ _ (mul_star_self_nonneg _) fun i => by
    have he := hzero i (x * j (star (T x)))
    rwa [hR x (star (T x))] at he
  exact mul_star_self_eq_zero.mp hz

/-- Positivity and the exact signed splitting are lifted from the scalar
Jordan equations using module cutdowns and joint faithfulness. -/
theorem RelativeSigns.pieces_of_compatible (d : RelativeSigns j)
    (φ : I → P →ₚ[ℂ] ℂ) (hφ : JointlyFaithful φ) (S : A →L[ℂ] P)
    (hL : LeftModuleMap j S) (hR : RightModuleMap j S)
    (hStar : ∀ x, S (star x) = star (S x)) (h : d.ScalarCompatible φ S) :
    (∀ x, 0 ≤ x → 0 ≤ d.positivePiece S x) ∧
    (∀ x, 0 ≤ x → 0 ≤ d.negativePiece S x) ∧
    S = d.positivePiece S - d.negativePiece S := by
  refine ⟨positive_of_scalarSlices φ hφ (d.positivePiece_left hL) (d.positivePiece_right hR)
    (compress_map_star hStar d.plusProjection.isSelfAdjoint) h.1, ?_, ?_⟩
  · apply positive_of_scalarSlices φ hφ (d.negativePiece_left hL) (d.negativePiece_right hR) _ h.2.1
    intro x
    simp only [RelativeSigns.negativePiece, neg_apply,
      compress_map_star hStar d.minusProjection.isSelfAdjoint, star_neg]
  · apply sub_eq_zero.mp
    apply scalarSlices_separate_rightModule φ hφ (j := j)
    · intro x p
      simp only [sub_apply, hR x p, d.positivePiece_right hR x p,
        d.negativePiece_right hR x p, sub_mul]
    · intro i x
      simp only [sub_apply, map_sub, h.2.2 i x, sub_self]

end Compatibility

section Cap

variable {P A : Type*} [CStarAlgebra P] [CStarAlgebra A]
variable {j : P →⋆ₐ[ℂ] A}

theorem RelativeSigns.reverse_orthogonal (d : RelativeSigns j) : d.minus * d.plus = 0 := by
  simpa only [star_mul, d.plusProjection.isSelfAdjoint.star_eq,
    d.minusProjection.isSelfAdjoint.star_eq, star_zero] using congrArg star d.orthogonal

/-- The difference of the two orthogonal sign projections is contractive. -/
theorem RelativeSigns.norm_sign_le_one (d : RelativeSigns j) : ‖d.plus - d.minus‖ ≤ 1 := by
  have horth : IsStarOrtho d.plus d.minus :=
    (d.plusProjection.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
      d.minusProjection.isSelfAdjoint).mpr d.orthogonal
  have hp := horth.isStarProjection_add d.plusProjection d.minusProjection
  have hprod : star (d.plus - d.minus) * (d.plus - d.minus) = d.plus + d.minus := by
    simp only [star_sub, d.plusProjection.isSelfAdjoint.star_eq, d.minusProjection.isSelfAdjoint.star_eq,
      sub_mul, mul_sub, d.orthogonal, d.reverse_orthogonal,
      d.plusProjection.isIdempotentElem.eq, d.minusProjection.isIdempotentElem.eq, sub_zero,
      zero_sub, sub_neg_eq_add]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, pow_two, ← CStarRing.norm_star_mul_self, hprod]
  exact IsStarProjection.norm_le _ hp

/-- This single contraction simultaneously norms the two positive units. -/
theorem RelativeSigns.evaluate_sign (d : RelativeSigns j) (S : A →L[ℂ] P)
    (hS : S = d.positivePiece S - d.negativePiece S) :
    S (d.plus - d.minus) = d.positivePiece S 1 + d.negativePiece S 1 := by
  have hp : d.plus * (d.plus - d.minus) * d.plus = d.plus * 1 * d.plus := by
    simp only [mul_sub, d.orthogonal, sub_zero, mul_one, d.plusProjection.isIdempotentElem.eq]
  have hn : d.minus * (d.plus - d.minus) * d.minus = -(d.minus * 1 * d.minus) := by
    simp only [mul_sub, d.reverse_orthogonal, zero_sub, neg_mul, mul_one,
      d.minusProjection.isIdempotentElem.eq]
  have hx : S (d.plus - d.minus) = d.positivePiece S (d.plus - d.minus) -
      d.negativePiece S (d.plus - d.minus) := DFunLike.congr_fun hS _
  rw [hx]
  simp only [RelativeSigns.positivePiece, RelativeSigns.negativePiece, compress_apply,
    neg_apply, hp, hn, map_neg, neg_neg]
  exact sub_eq_add_neg _ _

theorem RelativeSigns.norm_totalUnit_le (d : RelativeSigns j) (S : A →L[ℂ] P)
    (hS : S = d.positivePiece S - d.negativePiece S) :
    ‖d.positivePiece S 1 + d.negativePiece S 1‖ ≤ ‖S‖ := by
  rw [← d.evaluate_sign S hS]
  exact (S.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) d.norm_sign_le_one)

variable [PartialOrder P] [StarOrderedRing P]

/-- Central cap on the total unit, and the resulting two-sided scalar
bounds on the positive unit and negative unit. -/
theorem RelativeSigns.unit_caps (d : RelativeSigns j) (S : A →L[ℂ] P)
    (hL : LeftModuleMap j S) (hR : RightModuleMap j S)
    (hS : S = d.positivePiece S - d.negativePiece S)
    (hp : 0 ≤ d.positivePiece S 1) (hn : 0 ≤ d.negativePiece S 1)
    {c C : ℝ} (hfloor : algebraMap ℝ P c ≤ S 1) (hC : ‖S‖ ≤ C) :
    d.positivePiece S 1 ∈ Subalgebra.center ℂ P ∧
    d.negativePiece S 1 ∈ Subalgebra.center ℂ P ∧
    d.positivePiece S 1 + d.negativePiece S 1 ≤ algebraMap ℝ P C ∧
    algebraMap ℝ P c ≤ d.positivePiece S 1 ∧
    d.negativePiece S 1 ≤ algebraMap ℝ P ((C - c) / 2) := by
  let k := d.positivePiece S 1
  let m := d.negativePiece S 1
  have hs : S 1 = k - m := DFunLike.congr_fun hS (1 : A)
  have hsum : k + m ≤ algebraMap ℝ P C :=
    ((IsSelfAdjoint.of_nonneg (add_nonneg hp hn)).le_algebraMap_norm_self _).trans
      (algebraMap_mono P ((d.norm_totalUnit_le S hS).trans hC))
  have hk : algebraMap ℝ P c ≤ k := hfloor.trans (by rw [hs]; exact sub_le_self k hn)
  have htwo : (2 : ℝ) • m ≤ algebraMap ℝ P (C - c) := by
    rw [show (2 : ℝ) • m = (k + m) - (k - m) by rw [two_smul]; abel, map_sub]
    rw [hs] at hfloor
    exact sub_le_sub hsum hfloor
  have hhalf := smul_le_smul_of_nonneg_left htwo (by positivity : 0 ≤ (2 : ℝ)⁻¹)
  rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, Algebra.smul_def, ← map_mul] at hhalf
  refine ⟨unitValue_mem_center j (d.positivePiece S) (d.positivePiece_left hL)
      (fun p x => d.positivePiece_right hR x p),
    unitValue_mem_center j (d.negativePiece S) (d.negativePiece_left hL)
      (fun p x => d.negativePiece_right hR x p), hsum, hk, ?_⟩
  simpa only [div_eq_inv_mul] using hhalf

end Cap

section Concrete

open ConcreteVectorState UltraweakOperations TwoSidedFloor RectangularObservation
open scoped InnerProductSpace

attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra

/-- The standard positive vector functionals form a jointly faithful
family even when there is no single faithful normal state. -/
theorem jointlyFaithful_positiveVectorFunctional :
    JointlyFaithful (fun v => (positiveVectorFunctional M v).toPositiveLinearMap) := by
  intro a _ h
  have hn (v : H) : ⟪a.val.toLinearMap v, v⟫_ℂ = 0 := by
    have hv : ⟪v, a.val v⟫_ℂ = 0 := h v
    change ⟪a.val v, v⟫_ℂ = 0
    rw [← inner_conj_symm, hv, map_zero]
  have he := (inner_map_self_eq_zero a.val.toLinearMap).mp hn
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun he v

/-- Both halves of the compression are multiplication by fixed operators
in the concrete algebra, so no weak-to-ultraweak step is used here. -/
theorem compress_isUltraweak {S : A →L[ℂ] P} (hS : IsUltraweak M N S) (e : A) :
    IsUltraweak M N (compress S e) := by
  have he : ∀ T ∈ N, e.val.comp (T.comp e.val) ∈ N := by
    intro T hT
    change e.val * T * e.val ∈ N
    exact mul_mem (mul_mem e.property hT) e.property
  exact @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology N) (ultraweakTopology M)
    _ _ hS (continuous_ultraweak_sandwich N N e.val e.val he)

/-- Once the compatible relative signs are supplied, the positive part
normalizes to an actual ultraweakly continuous CP bimodule retraction.
This theorem does not construct the signs or appeal to their existence. -/
theorem exists_ultraweak_expectation_of_compatible_signs
    (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (d : RelativeSigns j) (φ : I → P →ₚ[ℂ] ℂ) (hφ : JointlyFaithful φ) (S : A →L[ℂ] P)
    (hL : LeftModuleMap j S) (hR : RightModuleMap j S)
    (hStar : ∀ x, S (star x) = star (S x)) (hNormal : IsUltraweak M N S)
    (hSigns : d.ScalarCompatible φ S) {c : ℝ} (hc : 0 < c) (hFloor : algebraMap ℝ P c ≤ S 1) :
    ∃ E : A →L[ℂ] P, ExpectationGap.Statement.IsExpectation j E ∧ IsUltraweak M N E := by
  obtain ⟨hp, hm, hsplit⟩ := d.pieces_of_compatible φ hφ S hL hR hStar hSigns
  have he : S 1 = d.positivePiece S 1 - d.negativePiece S 1 := DFunLike.congr_fun hsplit (1 : A)
  have hf : algebraMap ℝ P c ≤ d.positivePiece S 1 := hFloor.trans (by
    rw [he]
    exact sub_le_self _ (hm 1 zero_le_one))
  exact exists_ultraweak_expectation_of_positive_floor N M j (d.positivePiece S) hp
    (d.positivePiece_left hL) (fun p x => d.positivePiece_right hR x p)
    (compress_isUltraweak M N hNormal d.plus) hc hf

/-- The 1×1 identity matrix test is the scalar unit floor in the range.
This uses representation on the actual Hilbert sum over Unit. -/
theorem unitFloor_of_matrixFloor
    (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (S : A →L[ℂ] P) {δ : ℝ}
    (hStar : ∀ x, S (star x) = star (S x))
    (hFloor : MatrixFloor j M.toStarSubalgebra.subtype S δ) :
    algebraMap ℝ P (1 - δ) ≤ S 1 := by
  let X : Matrix Unit Unit P := fun _ _ => 1
  have hX : matrixOp M.toStarSubalgebra.subtype X = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply (WithLp.ext_iff 2).mpr
    funext i
    simp [matrixOp, X, ContinuousLinearMap.one_def]
  have hmat := hFloor Unit X (by rw [hX]; exact zero_le_one) (by rw [hX])
  rw [hX] at hmat
  have hscalar : (algebraMap ℝ P (1 - δ)).val = 1 - (δ : ℂ) • 1 := by
    rw [map_sub, map_one]
    change (1 : H →L[ℂ] H) - (algebraMap ℝ P δ).val = _
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hs : IsSelfAdjoint ((δ : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hT : IsSelfAdjoint (S 1).val := by
    change star (S 1).val = (S 1).val
    have he : star (S 1) = S 1 := by simpa only [star_one] using (hStar 1).symm
    exact congrArg Subtype.val he
  change (algebraMap ℝ P (1 - δ)).val ≤ (S 1).val
  rw [hscalar]
  have hId : IsSelfAdjoint (1 : H →L[ℂ] H) := by rw [IsSelfAdjoint, star_one]
  apply le_of_realCoefficient_le (hId.sub hs) hT
  intro v
  let u : PiLp 2 fun _ : Unit => H := WithLp.toLp 2 (fun _ => v)
  have hv := realCoefficient_mono hmat u
  change (⟪u, ((1 : (PiLp 2 fun _ : Unit => H) →L[ℂ] (PiLp 2 fun _ : Unit => H)) -
    (δ : ℂ) • 1) u⟫_ℂ).re ≤
    (⟪u, amplify M.toStarSubalgebra.subtype S (X.map j) u⟫_ℂ).re at hv
  change (⟪v, ((1 : H →L[ℂ] H) - (δ : ℂ) • 1) v⟫_ℂ).re ≤ (⟪v, (S 1).val v⟫_ℂ).re
  have hu : ‖(WithLp.toLp 2 (fun _ : Unit => v) : PiLp 2 fun _ : Unit => H)‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
  have hXmap : X.map j = fun _ _ : Unit => (1 : A) := by
    apply Matrix.ext
    intro i k
    change j (1 : P) = 1
    exact map_one j
  have hAmp : amplify M.toStarSubalgebra.subtype S (fun _ _ : Unit => (1 : A)) =
      rectangle (fun _ _ : Unit => (S 1).val) := rfl
  rw [hXmap, hAmp] at hv
  simpa [PiLp.inner_apply, u, hu, ContinuousLinearMap.one_def] using hv

/-- A matrix floor of size δ<1 supplies the positive scalar needed
to normalize the positive sign compression. -/
theorem exists_ultraweak_expectation_of_matrixFloor_and_compatible_signs
    (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (d : RelativeSigns j) (φ : I → P →ₚ[ℂ] ℂ) (hφ : JointlyFaithful φ) (S : A →L[ℂ] P)
    (hL : LeftModuleMap j S) (hR : RightModuleMap j S)
    (hStar : ∀ x, S (star x) = star (S x)) (hNormal : IsUltraweak M N S)
    (hSigns : d.ScalarCompatible φ S) {δ : ℝ} (hδ : δ < 1)
    (hFloor : MatrixFloor j M.toStarSubalgebra.subtype S δ) :
    ∃ E : A →L[ℂ] P, ExpectationGap.Statement.IsExpectation j E ∧ IsUltraweak M N E :=
  exists_ultraweak_expectation_of_compatible_signs M N j d φ hφ S hL hR hStar hNormal hSigns
    (sub_pos.mpr hδ) (unitFloor_of_matrixFloor M N j S hStar hFloor)

end Concrete

end
end ExpectationGap.SignedBimoduleCentralCap
