import ConcreteCornerAlgebra
import CentralSupportSOT
import DecreasingEffectsConverge
import SupportPowers
import NormalizeNormalExpectation
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# The expectation route from a corner-central vector

A nonzero central vector gives a nonzero positive centralizing
functional. If its restriction is ultraweakly continuous, its trace
has a central support on which it is faithful. The centralizing
functional can therefore be localized to a faithful tracial
restriction before applying tracial GNS compression.

A direct extension preserving the original vector need not be square
summable. For instance use the product of the matrix algebras
`M_n(ℂ)` on the direct sum of their Hilbert–Schmidt correspondences.
For rank-one corner units `p_n`, the central corner vector with
components `p_n / n` is square summable; any central vector with
that compression would have components `1_n / n`, of divergent
total squared norm.
-/

noncomputable section

open ContinuousLinearMap MulOpposite Set Filter
open scoped BigOperators Topology InnerProduct InnerProductSpace ComplexOrder

namespace Candidate2CornerFixed

local notation "𝓑(" K ")" => (K →L[ℂ] K)

section Coefficients

variable {A B K : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Agreement of left and right actions on a vector, with the right
action coming from the opposite of the possibly smaller algebra. -/
def CentralVector (j : B →⋆ₐ[ℂ] A) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Bᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) : Prop :=
  ∀ b, L (j b) ξ = R (op b) ξ

/-- The orbit-fixed condition on unitaries implies the full linear
central-vector condition. -/
theorem centralVector_of_unitaries [PartialOrder B] [StarOrderedRing B]
    (j : B →⋆ₐ[ℂ] A) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Bᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)
    (hu : ∀ b : unitary B, L (j b) ξ = R (op (b : B)) ξ) :
    CentralVector j L R ξ := by
  intro b
  have hb : b ∈ Submodule.span ℂ (unitary B : Set B) := by
    rw [CStarAlgebra.span_unitary]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => L (j x) ξ = R (op x) ξ)
    (fun x hx => hu ⟨x, hx⟩) ?_ ?_ ?_ hb
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, op_add, add_apply, hx, hy]
  · intro t x _ hx
    simp only [map_smul, op_smul, smul_apply, hx]

/-- The left vector coefficient in the ambient C⋆-algebra. -/
def functional (L : A →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) : A →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp ((ContinuousLinearMap.apply ℂ K ξ).comp
    (L.toAlgHom.toLinearMap.mkContinuous 1 fun a => by
      change ‖L a‖ ≤ 1 * ‖a‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le L a))

@[simp] theorem functional_apply (L : A →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) (a : A) :
    functional L ξ a = ⟪ξ, L a ξ⟫_ℂ := rfl

@[simp] theorem functional_one (L : A →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) :
    functional L ξ 1 = (↑(‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [functional_apply, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

theorem functional_star_mul_self (L : A →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) (a : A) :
    functional L ξ (star a * a) = (↑(‖L a ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [functional_apply, map_mul, map_star, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

theorem functional_ne_zero (L : A →⋆ₐ[ℂ] 𝓑(K)) {ξ : K} (hξ : ξ ≠ 0) :
    functional L ξ ≠ 0 := by
  intro h
  have h1 : (↑(‖ξ‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [← functional_one L, h, zero_apply]
  exact hξ (norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast h1)))

theorem functional_nonneg [PartialOrder A] [StarOrderedRing A]
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) {a : A} (ha : 0 ≤ a) :
    0 ≤ functional L ξ a := by
  rw [functional_apply]
  have hL : 0 ≤ L a := by simpa only [map_zero] using (OrderHomClass.mono L ha)
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hL).inner_nonneg_right ξ

/-- A central vector yields a functional centralizing the smaller algebra.
In particular its restriction to the smaller algebra is tracial. -/
theorem functional_centralizes (j : B →⋆ₐ[ℂ] A) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Bᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) (hcomm : ∀ a b, Commute (L a) (R b))
    (hξ : CentralVector j L R ξ) (a : A) (b : B) :
    functional L ξ (j b * a) = functional L ξ (a * j b) := by
  simp only [functional_apply, map_mul, mul_apply_eq_comp]
  calc
    _ = ⟪L (j (star b)) ξ, L a ξ⟫_ℂ := by
      rw [map_star, map_star, star_eq_adjoint, adjoint_inner_left]
    _ = ⟪R (op (star b)) ξ, L a ξ⟫_ℂ := by rw [hξ (star b)]
    _ = ⟪ξ, R (op b) (L a ξ)⟫_ℂ := by
      change ⟪R (star (op b)) ξ, L a ξ⟫_ℂ = _
      rw [map_star, star_eq_adjoint, adjoint_inner_left]
    _ = _ := by
      rw [hξ b]
      exact congrArg (fun T : 𝓑(K) => ⟪ξ, T ξ⟫_ℂ) (hcomm a (op b)).eq.symm

end Coefficients

section Normal

open ExpectationGap.ConcreteVectorState

attribute [local instance] cstarAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem functional_ultraweak (S : VonNeumannAlgebra H) (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K))
    (ξ : K) (hρ : Continuous[ultraweakTopology S, inferInstance] (fun a : WOTCarrier S =>
      ContinuousLinearMapWOT.ofCLM (ρ (wotToNorm S a)))) :
    Continuous[ultraweakTopology S, inferInstance] (fun a : WOTCarrier S =>
      functional ρ ξ (wotToNorm S a)) := by
  let _ : TopologicalSpace (WOTCarrier S) := ultraweakTopology S
  exact ContinuousLinearMapWOT.continuous_inner_apply hρ ξ ξ

end Normal


section CentralSupport

open ExpectationGap.ConcreteVectorState ExpectationGap.DecreasingEffects
open scoped CStarAlgebra

attribute [local instance] cstarAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (S : VonNeumannAlgebra H) (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)

/-- Only scalar normality of the vector coefficient is used to
construct its support in the defining representation. -/
def NormalCoefficient : Prop :=
  Continuous[ultraweakTopology S, inferInstance] (fun a : WOTCarrier S =>
    functional ρ ξ (wotToNorm S a))

theorem functional_eq_zero_iff_norm_sq {a : S.toStarSubalgebra} :
    functional ρ ξ (star a * a) = 0 ↔ ρ a ξ = 0 := by
  rw [functional_star_mul_self, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]

theorem functional_eq_zero_iff_projection {q : S.toStarSubalgebra} (hq : IsStarProjection q) :
    functional ρ ξ q = 0 ↔ ρ q ξ = 0 := by
  simpa only [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] using
    (functional_eq_zero_iff_norm_sq S ρ ξ (a := q))

set_option maxHeartbeats 1000000 in
theorem functional_tendsto_of_bounded_strong {α : Type*} {l : Filter α}
    (hnorm : NormalCoefficient S ρ ξ) (b : α → S.toStarSubalgebra) (c : S.toStarSubalgebra)
    {r : ℝ} (hbound : ∀ᶠ i in l, ‖(b i).val‖ ≤ r)
    (happly : ∀ x, Tendsto (fun i => (b i).val x) l (𝓝 (c.val x))) :
    Tendsto (fun i => functional ρ ξ (b i)) l (𝓝 (functional ρ ξ c)) := by
  have hw : Tendsto (fun i => normToWOT S (b i)) l (𝓝 (normToWOT S c)) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact tendsto_const_nhds.inner (happly x)
  have hu : Tendsto (fun i => normToWOT S (b i)) l
      (@nhds _ (ultraweakTopology S) (normToWOT S c)) :=
    tendsto_ultraweak_of_wot_of_bounded S (f := fun i => normToWOT S (b i)) (T := normToWOT S c)
      hw hbound
  have hc : Tendsto (fun a : WOTCarrier S => functional ρ ξ (wotToNorm S a))
      (@nhds _ (ultraweakTopology S) (normToWOT S c))
      (𝓝 (functional ρ ξ (wotToNorm S (normToWOT S c)))) :=
    @Continuous.tendsto _ _ (ultraweakTopology S) inferInstance _ hnorm (normToWOT S c)
  have hident (a : S.toStarSubalgebra) : wotToNorm S (normToWOT S a) = a := Subtype.ext rfl
  simpa only [Function.comp_def, hident] using hc.comp hu

/-- The range-support projection of an element belongs to the null
family whenever its adjoint annihilates the cyclic vector. -/
private theorem exists_null_range_projection (hnorm : NormalCoefficient S ρ ξ)
    (a : S.toStarSubalgebra) (ha : ρ (star a) ξ = 0) :
    ∃ q : S.toStarSubalgebra, IsStarProjection q ∧ ρ q ξ = 0 ∧
      q.val.range = a.val.range.topologicalClosure := by
  let b := a * star a
  let r := ‖b.val‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 ≤ b.val := by
    change 0 ≤ a.val * star a.val
    exact mul_star_self_nonneg _
  let d : S.toStarSubalgebra := r⁻¹ • b
  have hdval : d.val = r⁻¹ • b.val := rfl
  have hd0 : 0 ≤ d.val := by
    rw [hdval]
    exact smul_nonneg (inv_nonneg.mpr hr.le) hb
  have hd1 : d.val ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hd0).mp
    rw [hdval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_one₀ hr).2 (le_add_of_nonneg_right zero_le_one)
  let e : S.toStarSubalgebra := 1 - d
  have he0 : 0 ≤ e.val := sub_nonneg.mpr hd1
  have he1 : e.val ≤ 1 := sub_le_self _ hd0
  let s : S.toStarSubalgebra :=
    ⟨Candidate2Support.fixedProjection e.val, Candidate2Support.fixedProjection_mem S e.property⟩
  have hs' : IsStarProjection s.val := Candidate2Support.isStarProjection_fixedProjection _
  have hs : IsStarProjection s :=
    ⟨Subtype.ext hs'.isIdempotentElem.eq, Subtype.ext hs'.isSelfAdjoint.star_eq⟩
  let q : S.toStarSubalgebra := 1 - s
  have hq : IsStarProjection q := hs.one_sub
  have hdξ : ρ d ξ = 0 := by
    change ρ.toLinearMap (r⁻¹ • b) ξ = 0
    rw [LinearMap.map_smul_of_tower, smul_apply]
    change r⁻¹ • ρ (a * star a) ξ = 0
    rw [map_mul, mul_apply_eq_comp, ha, map_zero, smul_zero]
  have heξ : ρ e ξ = ξ := by simp [e, hdξ]
  have hp (n : ℕ) : ρ (e ^ n) ξ = ξ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, heξ]
  have hzlim := functional_tendsto_of_bounded_strong S ρ ξ hnorm (fun n : ℕ => e ^ n) s
    (r := 1) (Eventually.of_forall fun n => by
      change ‖e.val ^ n‖ ≤ 1
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (CStarAlgebra.pow_nonneg _ _ he0)).2
        (by simpa only [pow_zero] using CStarAlgebra.pow_antitone he1 he0 (Nat.zero_le n)))
    (fun x => Candidate2Support.powers_apply_tendsto e.val he0 he1 x)
  have hc : Tendsto (fun n : ℕ => functional ρ ξ (e ^ n)) atTop (𝓝 (functional ρ ξ 1)) := by
    simp only [functional_apply, hp, map_one, one_apply_eq_self]
    exact tendsto_const_nhds
  have hφq : functional ρ ξ q = 0 := by
    change functional ρ ξ (1 - s) = 0
    rw [map_sub, tendsto_nhds_unique hzlim hc, sub_self]
  have hrange : q.val.range = d.val.range.topologicalClosure := by
    change (1 - Candidate2Support.fixedProjection e.val).range = _
    rw [Candidate2Support.complement_range_fixedProjection e.val (IsSelfAdjoint.of_nonneg he0)]
    have hcancel : (1 : 𝓑(H)) - e.val = d.val := sub_sub_cancel _ _
    rw [hcancel]
  have hker : d.val.ker = a.val.adjoint.ker := by
    calc
      _ = b.val.ker := by
        ext x
        change (r⁻¹ • b.val) x = 0 ↔ b.val x = 0
        rw [smul_apply, smul_eq_zero_iff_right (inv_ne_zero (ne_of_gt hr))]
      _ = _ := by
        change (a.val * star a.val).ker = a.val.adjoint.ker
        rw [star_eq_adjoint]
        simpa only [adjoint_adjoint, ← mul_def] using a.val.adjoint.ker_adjoint_comp_self
  have hqr : q.val.range = a.val.range.topologicalClosure := calc
    _ = d.val.range.topologicalClosure := hrange
    _ = d.val.kerᗮ := by
      simpa only [(IsSelfAdjoint.of_nonneg hd0).adjoint_eq] using d.val.orthogonal_ker.symm
    _ = a.val.range.topologicalClosure := by rw [hker, orthogonal_ker, adjoint_adjoint]
  exact ⟨q, hq, (functional_eq_zero_iff_projection S ρ ξ hq).mp hφq, hqr⟩


/-- A nonzero normal trace vector has a nonzero central support on
which its trace is faithful. More precisely the complement is the
two-sided annihilator of the vector. -/
theorem exists_central_support (hnorm : NormalCoefficient S ρ ξ) (hξ : ξ ≠ 0)
    (hτ : ∀ a b, functional ρ ξ (a * b) = functional ρ ξ (b * a)) :
    ∃ c : S.toStarSubalgebra, IsStarProjection c ∧ c ≠ 0 ∧ (∀ a, Commute c a) ∧
      ρ c ξ = ξ ∧ (∀ a, ρ a ξ = 0 ↔ c * a = 0) := by
  let allowed : Set 𝓑(H) := {a | ∃ ha : a ∈ S, IsStarProjection a ∧ ρ ⟨a, ha⟩ ξ = 0}
  obtain ⟨C, hC, horth, hmax⟩ := ExpectationGap.CentralSupport.exists_maximal_pairwise allowed
    (fun a b => a * b = 0)
  have hvMem (v : C) : v.val ∈ S := Classical.choose (hC v.property)
  let vS (v : C) : S.toStarSubalgebra := ⟨v.val, hvMem v⟩
  have hvproj (v : C) : IsStarProjection v.val := (Classical.choose_spec (hC v.property)).1
  have hvnull (v : C) : ρ (vS v) ξ = 0 := (Classical.choose_spec (hC v.property)).2
  have hvinit (v : C) : star v.val * v.val = v.val := by
    rw [(hvproj v).isSelfAdjoint.star_eq, (hvproj v).isIdempotentElem.eq]
  have hcub : ∀ v ∈ C, v * star v * v = v := by
    intro v hv
    have h := hvproj ⟨v, hv⟩
    exact (mul_assoc _ _ _).trans (by rw [hvinit ⟨v, hv⟩, h.isIdempotentElem.eq])
  have ho : C.Pairwise (fun a b => (star a * a) * (star b * b) = 0) := by
    intro a ha b hb hab
    have he := horth ha hb hab
    change a * b = 0 at he
    change (star a * a) * (star b * b) = 0
    rw [hvinit ⟨a, ha⟩, hvinit ⟨b, hb⟩, he]
  let z : S.toStarSubalgebra :=
    ⟨ExpectationGap.CentralSupport.coverProjection C,
      ExpectationGap.CentralSupport.coverProjection_mem S (fun v hv => hvMem ⟨v, hv⟩)⟩
  have hz' : IsStarProjection z.val := ExpectationGap.CentralSupport.coverProjection_projection C
  have hz : IsStarProjection z :=
    ⟨Subtype.ext hz'.isIdempotentElem.eq, Subtype.ext hz'.isSelfAdjoint.star_eq⟩
  let t (F : Finset C) : S.toStarSubalgebra := ⟨ExpectationGap.CentralSupport.finiteSupport C F,
    by
      apply sum_mem
      intro v _
      exact mul_mem (star_mem (hvMem v)) (hvMem v)⟩
  have hts (F : Finset C) : t F = ∑ v ∈ F, vS v := by
    apply Subtype.ext
    change ExpectationGap.CentralSupport.finiteSupport C F = S.toStarSubalgebra.subtype (∑ v ∈ F, vS v)
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ => hvinit v
  have htn (F : Finset C) : ρ (t F) ξ = 0 := by
    rw [hts, map_sum, sum_apply]
    exact Finset.sum_eq_zero fun v _ => hvnull v
  have hb : ∀ᶠ F : Finset C in (atTop : Filter (Finset C)), ‖(t F).val‖ ≤ 1 :=
    Eventually.of_forall fun F =>
      (ExpectationGap.CentralSupport.finiteSupport_projection hcub ho F).norm_le
  have hφz := functional_tendsto_of_bounded_strong S ρ ξ hnorm t z hb
    (ExpectationGap.CentralSupport.finiteSupport_tendsto_apply hcub ho)
  have h0 : Tendsto (fun F : Finset C => functional ρ ξ (t F)) atTop (𝓝 0) := by
    simp only [functional_apply, htn, inner_zero_right]
    exact tendsto_const_nhds
  have hzn : ρ z ξ = 0 :=
    (functional_eq_zero_iff_projection S ρ ξ hz).1 (tendsto_nhds_unique hφz h0)
  have hcover (v : C) : z.val * v.val = v.val := by
    have h := ExpectationGap.CentralSupport.coverProjection_mul_initial v.property
    simpa only [hvinit v] using h
  have hstar {a : S.toStarSubalgebra} (ha : ρ a ξ = 0) : ρ (star a) ξ = 0 := by
    apply (functional_eq_zero_iff_norm_sq S ρ ξ).mp
    rw [star_star, hτ a (star a)]
    exact (functional_eq_zero_iff_norm_sq S ρ ξ).mpr ha
  have hz_all {a : S.toStarSubalgebra} (ha : ρ a ξ = 0) : z * a = a := by
    let b := (1 - z) * a
    have hbn : ρ b ξ = 0 := by
      change ρ ((1 - z) * a) ξ = 0
      rw [map_mul, mul_apply_eq_comp, ha, map_zero]
    obtain ⟨q, hq, hqn, hqr⟩ := exists_null_range_projection S ρ ξ hnorm b (hstar hbn)
    have hzb : z.val * b.val = 0 := by
      change z.val * ((1 - z.val) * a.val) = 0
      rw [← mul_assoc, hz'.mul_one_sub_self, zero_mul]
    have hker : b.val.range ≤ z.val.ker := by
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun hzb x
    have hqker : q.val.range ≤ z.val.ker := by
      rw [hqr]
      exact Submodule.topologicalClosure_minimal _ hker z.val.isClosed_ker
    have hzq : z.val * q.val = 0 := by
      ext x
      change q.val x ∈ z.val.ker
      exact hqker ⟨x, rfl⟩
    have hq' : IsStarProjection q.val := hq.map S.toStarSubalgebra.subtype
    have hqz : q.val * z.val = 0 := by
      simpa only [star_mul, hz'.isSelfAdjoint.star_eq, hq'.isSelfAdjoint.star_eq, star_zero]
        using congrArg star hzq
    have hqC : q.val ∈ C := by
      refine hmax q.val ⟨q.property, ⟨congrArg Subtype.val hq.isIdempotentElem.eq,
        congrArg Subtype.val hq.isSelfAdjoint.star_eq⟩, hqn⟩ ?_
      intro v hv _
      have hzv := hcover ⟨v, hv⟩
      have hqv : q.val * v = 0 := by
        calc
          _ = q.val * (z.val * v) := congrArg (q.val * ·) hzv.symm
          _ = 0 := by rw [← mul_assoc, hqz, zero_mul]
      exact ⟨hqv, by
        simpa only [star_mul, hq'.isSelfAdjoint.star_eq, (hvproj ⟨v, hv⟩).isSelfAdjoint.star_eq,
          star_zero] using congrArg star hqv⟩
    have hq0 : q.val = 0 := (hcover ⟨q.val, hqC⟩).symm.trans hzq
    have hb' : b = 0 := by
      apply Subtype.ext
      ext x
      have hbx : b.val x ∈ q.val.range := by
        rw [hqr]
        exact b.val.range.le_topologicalClosure ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hbx
      change q.val y = b.val x at hy
      rw [hq0, zero_apply] at hy
      exact hy.symm
    change (1 - z) * a = 0 at hb'
    rw [sub_mul, one_mul, sub_eq_zero] at hb'
    exact hb'.symm
  have hz_comm (a : S.toStarSubalgebra) : Commute z a := by
    have hl := hz_all (a := a * z) (by rw [map_mul, mul_apply_eq_comp, hzn, map_zero])
    have hr := hz_all (a := star a * z) (by rw [map_mul, mul_apply_eq_comp, hzn, map_zero])
    have he : (z * a) * z = z * a := by
      simpa only [star_mul, star_star, hz.isSelfAdjoint.star_eq] using congrArg star hr
    exact he.symm.trans ((mul_assoc _ _ _).trans hl)
  let c := 1 - z
  have hc : IsStarProjection c := hz.one_sub
  have hcξ : ρ c ξ = ξ := by simp [c, hzn]
  have hc0 : c ≠ 0 := fun h => hξ (hcξ.symm.trans (by rw [h, map_zero, zero_apply]))
  refine ⟨c, hc, hc0, fun a => (Commute.one_left a).sub_left (hz_comm a), hcξ, fun a => ?_⟩
  constructor
  · intro h
    change (1 - z) * a = 0
    rw [sub_mul, one_mul, hz_all h, sub_self]
  · intro h
    change (1 - z) * a = 0 at h
    rw [sub_mul, one_mul, sub_eq_zero] at h
    have he : a * z = a := (hz_comm a).eq.symm.trans h.symm
    nth_rw 1 [← he]
    rw [map_mul, mul_apply_eq_comp, hzn, map_zero]

end CentralSupport


section RestrictCoefficient

open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations
open Candidate2AlgebraCorner

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (S : VonNeumannAlgebra H) (c : S.toStarSubalgebra) (hc : IsStarProjection c)
local notation "C" => corner S c hc
local notation "D" => definingProjection S c hc

/-- Extension from a concrete corner is normal: it is a fixed
operator sandwich. -/
theorem continuous_corner_embedding :
    Continuous[ultraweakTopology C, ultraweakTopology S]
      (fun a : WOTCarrier C => normToWOT S (embedding S c hc (wotToNorm C a))) := by
  have hmem : ∀ a ∈ C, (includeRange D).comp (a.comp (toRange D)) ∈ S :=
    fun a ha => (mem_corner_iff_extend S c hc a).1 ha
  exact continuous_ultraweak_sandwich C S (includeRange D) (toRange D) hmem

/-- The bounded trace restriction to the concrete corner. -/
def cornerCoefficient (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (ξ : K) :
    (C).toStarSubalgebra →L[ℂ] ℂ :=
  let F : (C).toStarSubalgebra →ₗ[ℂ] S.toStarSubalgebra :=
    { toFun := embedding S c hc
      map_add' := map_add _
      map_smul' := map_smul _ }
  (functional ρ ξ).comp (F.mkContinuous 1 fun a => by
    change ‖embedding S c hc a‖ ≤ 1 * ‖a‖
    rw [one_mul, norm_embedding])

@[simp] theorem cornerCoefficient_apply (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)
    (a : (C).toStarSubalgebra) : cornerCoefficient S c hc ρ ξ a = functional ρ ξ (embedding S c hc a) :=
  rfl

theorem cornerCoefficient_nonneg (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)
    {a : (C).toStarSubalgebra} (ha : 0 ≤ a) : 0 ≤ cornerCoefficient S c hc ρ ξ a := by
  rw [cornerCoefficient_apply]
  apply functional_nonneg
  simpa only [map_zero] using OrderHomClass.mono (embedding S c hc) ha

theorem cornerCoefficient_normal (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)
    (hnorm : NormalCoefficient S ρ ξ) :
    Continuous[ultraweakTopology C, inferInstance]
      (fun a : WOTCarrier C => cornerCoefficient S c hc ρ ξ (wotToNorm C a)) :=
  @Continuous.comp _ _ _ (ultraweakTopology C) (ultraweakTopology S) inferInstance _ _
    hnorm (continuous_corner_embedding S c hc)

theorem cornerCoefficient_faithful (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)
    (hann : ∀ a, ρ a ξ = 0 ↔ c * a = 0)
    (a : (C).toStarSubalgebra) (ha : cornerCoefficient S c hc ρ ξ (star a * a) = 0) : a = 0 := by
  rw [cornerCoefficient_apply, map_mul, map_star] at ha
  have h := (hann (embedding S c hc a)).1 ((functional_eq_zero_iff_norm_sq S ρ ξ).1 ha)
  have hs : c * embedding S c hc a = embedding S c hc a := by
    nth_rw 1 [← embedding_unit S c hc]
    rw [← map_mul, one_mul]
  apply embedding_injective S c hc
  rw [map_zero, ← hs]
  exact h

/-- A nonzero normal trace coefficient localizes to a concrete central
corner and is faithful there. The coefficient retains its exact mass,
so a unit vector gives a normalized state. -/
theorem exists_faithful_normal_corner_trace (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K))
    {ξ : K} (hξ : ξ ≠ 0) (hnorm : NormalCoefficient S ρ ξ)
    (hτ : ∀ a b, functional ρ ξ (a * b) = functional ρ ξ (b * a)) :
    ∃ c : S.toStarSubalgebra, ∃ hc : IsStarProjection c,
      c ≠ 0 ∧ (∀ a, Commute c a) ∧ ρ c ξ = ξ ∧
      ∃ ψ : (corner S c hc).toStarSubalgebra →L[ℂ] ℂ,
        ψ 1 = (↑(‖ξ‖ ^ 2 : ℝ) : ℂ) ∧ (∀ a, 0 ≤ a → 0 ≤ ψ a) ∧
        (∀ a b, ψ (a * b) = ψ (b * a)) ∧ (∀ a, ψ (star a * a) = 0 → a = 0) ∧
        Continuous[ultraweakTopology (corner S c hc), inferInstance]
          (fun T : WOTCarrier (corner S c hc) => ψ (wotToNorm (corner S c hc) T)) := by
  obtain ⟨c, hc, hc0, hccomm, hcξ, hann⟩ := exists_central_support S ρ ξ hnorm hξ hτ
  refine ⟨c, hc, hc0, hccomm, hcξ, cornerCoefficient S c hc ρ ξ, ?_, ?_, ?_,
    cornerCoefficient_faithful S c hc ρ ξ hann, cornerCoefficient_normal S c hc ρ ξ hnorm⟩
  · rw [cornerCoefficient_apply, embedding_unit, functional_apply, hcξ, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  · exact fun _ => cornerCoefficient_nonneg S c hc ρ ξ
  · intro a b
    simp only [cornerCoefficient_apply, map_mul]
    exact hτ _ _

end RestrictCoefficient

end Candidate2CornerFixed
