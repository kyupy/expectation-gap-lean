import CornerFixedVectorExtension

/-! Support of a normal positive coefficient, without a tracial or
centrality hypothesis. -/

noncomputable section
open ContinuousLinearMap Set Filter
open scoped Topology InnerProduct InnerProductSpace ComplexOrder CStarAlgebra

namespace ExpectationGap.NormalCoefficientSupport
open Candidate2CornerFixed
open ExpectationGap.ConcreteVectorState ExpectationGap.DecreasingEffects
attribute [local instance] cstarAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (S : VonNeumannAlgebra H) (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K)
local notation "𝓑(" L ")" => (L →L[ℂ] L)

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


set_option maxHeartbeats 1400000 in
/-- A nonzero normal coefficient has a support with exact right annihilator. -/
theorem exists_coefficient_support (hnorm : NormalCoefficient S ρ ξ) (hξ : ξ ≠ 0) :
    ∃ c : S.toStarSubalgebra, IsStarProjection c ∧ c ≠ 0 ∧
      ρ c ξ = ξ ∧ (∀ a, ρ a ξ = 0 ↔ a * c = 0) := by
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
  let c := 1 - z
  have hc : IsStarProjection c := hz.one_sub
  have hcξ : ρ c ξ = ξ := by simp [c, hzn]
  have hcz0 : z * c = 0 := hz.mul_one_sub_self
  have hz_all {a : S.toStarSubalgebra} (ha : ρ a ξ = 0) : a * c = 0 := by
    let b := star (a * c)
    have hbξ : ρ (star b) ξ = 0 := by
      change ρ (star (star (a * c))) ξ = 0
      rw [star_star, map_mul, mul_apply_eq_comp, hcξ, ha]
    obtain ⟨q, hq, hqn, hqr⟩ := exists_null_range_projection S ρ ξ hnorm b hbξ
    have hzb : z.val * b.val = 0 := by
      have hb' : b = c * star a := by simp [b, star_mul, hc.isSelfAdjoint.star_eq]
      rw [hb']
      change z.val * (c.val * (star a).val) = 0
      rw [← mul_assoc, show z.val * c.val = 0 from congrArg Subtype.val hcz0, zero_mul]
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
    have hs := congrArg star hb'
    simpa only [b, star_star, star_zero] using hs
  have hne : c ≠ 0 := by
    intro hh
    apply hξ
    simpa only [hh, map_zero, zero_apply] using hcξ.symm
  refine ⟨c, hc, hne, hcξ, fun a => ⟨fun ha => hz_all ha, ?_⟩⟩
  intro ha
  have hx : ρ (a * c) ξ = ρ a ξ := by rw [map_mul, mul_apply_eq_comp, hcξ]
  rw [ha, map_zero, zero_apply] at hx
  exact hx.symm


end ExpectationGap.NormalCoefficientSupport
