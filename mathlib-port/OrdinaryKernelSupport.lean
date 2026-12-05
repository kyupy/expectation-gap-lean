import SupportPowers
import UltraweakOperations
import DecreasingEffectsConverge
import CentralSupportSOT

/-!
# Range projections in kernels of normal homomorphisms

For an element killed by a normal concrete homomorphism, the
projection onto its closed range is killed as well.
-/

noncomputable section
open ContinuousLinearMap Filter
open scoped InnerProductSpace Topology ComplexOrder CStarAlgebra

namespace ExpectationGap.OrdinaryKernelSupport
open ExpectationGap.ConcreteVectorState ExpectationGap.DecreasingEffects
attribute [local instance] cstarAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem exists_kernel_range_projection (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (ρ : M.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra)
    (hn : Continuous[ultraweakTopology M, ultraweakTopology P]
      (fun t : WOTCarrier M => normToWOT P (ρ (wotToNorm M t))))
    (a : M.toStarSubalgebra) (ha : ρ a = 0) :
    ∃ q : M.toStarSubalgebra, IsStarProjection q ∧ ρ q = 0 ∧
      q.val.range = a.val.range.topologicalClosure := by
  let b := a * star a
  let r := ‖b.val‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 ≤ b.val := mul_star_self_nonneg _
  let d : M.toStarSubalgebra := r⁻¹ • b
  have hdval : d.val = r⁻¹ • b.val := rfl
  have hd0 : 0 ≤ d.val := by
    rw [hdval]
    exact smul_nonneg (inv_nonneg.mpr hr.le) hb
  have hd1 : d.val ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hd0).mp
    rw [hdval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_one₀ hr).2 (le_add_of_nonneg_right zero_le_one)
  let e : M.toStarSubalgebra := 1 - d
  have he0 : 0 ≤ e.val := sub_nonneg.mpr hd1
  have he1 : e.val ≤ 1 := sub_le_self _ hd0
  let s : M.toStarSubalgebra :=
    ⟨Candidate2Support.fixedProjection e.val, Candidate2Support.fixedProjection_mem M e.property⟩
  have hs' : IsStarProjection s.val := Candidate2Support.isStarProjection_fixedProjection _
  have hs : IsStarProjection s :=
    ⟨Subtype.ext hs'.isIdempotentElem.eq, Subtype.ext hs'.isSelfAdjoint.star_eq⟩
  have hd : ρ d = 0 := by
    change ρ.toLinearMap (r⁻¹ • b) = 0
    rw [LinearMap.map_smul_of_tower]
    change r⁻¹ • ρ (a * star a) = 0
    rw [map_mul, ha, zero_mul, smul_zero]
  have he : ρ e = 1 := by simp [e, hd]
  have hpow (n : ℕ) : ρ (e ^ n) = 1 := by rw [map_pow, he, one_pow]
  have hw : Tendsto (fun n : ℕ => normToWOT M (e ^ n)) atTop (𝓝 (normToWOT M s)) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact tendsto_const_nhds.inner (Candidate2Support.powers_apply_tendsto e.val he0 he1 x)
  have hu : Tendsto (fun n : ℕ => normToWOT M (e ^ n)) atTop
      (@nhds _ (ultraweakTopology M) (normToWOT M s)) :=
    tendsto_ultraweak_of_wot_of_bounded M hw (Eventually.of_forall fun n => by
      change ‖e.val ^ n‖ ≤ 1
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (CStarAlgebra.pow_nonneg _ _ he0)).2
        (by simpa only [pow_zero] using CStarAlgebra.pow_antitone he1 he0 (Nat.zero_le n)))
  have hρw : Continuous[ultraweakTopology M, inferInstance]
      (fun t : WOTCarrier M => normToWOT P (ρ (wotToNorm M t))) := by
    let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
    exact @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) inferInstance _ _
      (continuous_ultraweak_to_wot P) hn
  have hc := (@Continuous.tendsto _ _ (ultraweakTopology M) inferInstance _ hρw (normToWOT M s)).comp hu
  have hid (x : M.toStarSubalgebra) : wotToNorm M (normToWOT M x) = x := Subtype.ext rfl
  have hlim : Tendsto (fun n : ℕ => normToWOT P (ρ (e ^ n))) atTop (𝓝 (normToWOT P (ρ s))) := by
    simpa only [Function.comp_def, hid] using hc
  have hcon : Tendsto (fun n : ℕ => normToWOT P (ρ (e ^ n))) atTop (𝓝 (normToWOT P 1)) := by
    simp only [hpow]
    exact tendsto_const_nhds
  have hρs : ρ s = 1 := by
    have z := tendsto_nhds_unique hlim hcon
    exact Subtype.ext (congrArg (fun t : WOTCarrier P => ContinuousLinearMapWOT.toCLM t.val) z)
  let q : M.toStarSubalgebra := 1 - s
  have hq : IsStarProjection q := hs.one_sub
  have hrange : q.val.range = d.val.range.topologicalClosure := by
    change (1 - Candidate2Support.fixedProjection e.val).range = _
    rw [Candidate2Support.complement_range_fixedProjection e.val (IsSelfAdjoint.of_nonneg he0)]
    have hcancel : (1 : H →L[ℂ] H) - e.val = d.val := sub_sub_cancel _ _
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
  exact ⟨q, hq, by simp [q, hρs], hqr⟩


/-- The kernel of a normal unital star homomorphism is precisely the ideal
generated by a central orthogonal projection in its domain. -/
theorem exists_central_kernel_projection (S : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra)
    (hn : Continuous[ultraweakTopology S, ultraweakTopology P]
      (fun t : WOTCarrier S => normToWOT P (ρ (wotToNorm S t)))) :
    ∃ z : S.toStarSubalgebra, IsStarProjection z ∧ (∀ a, Commute z a) ∧ ρ z = 0 ∧
      (∀ a, ρ a = 0 ↔ z * a = a) := by
  let allowed : Set (H →L[ℂ] H) := {a | ∃ ha : a ∈ S, IsStarProjection a ∧ ρ ⟨a, ha⟩ = 0}
  obtain ⟨C, hC, horth, hmax⟩ := ExpectationGap.CentralSupport.exists_maximal_pairwise allowed
    (fun a b => a * b = 0)
  have hvMem (v : C) : v.val ∈ S := Classical.choose (hC v.property)
  let vS (v : C) : S.toStarSubalgebra := ⟨v.val, hvMem v⟩
  have hvproj (v : C) : IsStarProjection v.val := (Classical.choose_spec (hC v.property)).1
  have hvnull (v : C) : ρ (vS v) = 0 := (Classical.choose_spec (hC v.property)).2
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
  have htn (F : Finset C) : ρ (t F) = 0 := by
    rw [hts, map_sum]
    exact Finset.sum_eq_zero fun v _ => hvnull v
  have hb : ∀ᶠ F : Finset C in (atTop : Filter (Finset C)), ‖(t F).val‖ ≤ 1 :=
    Eventually.of_forall fun F =>
      (ExpectationGap.CentralSupport.finiteSupport_projection hcub ho F).norm_le
  have hw : Tendsto (fun F : Finset C => normToWOT S (t F)) atTop (𝓝 (normToWOT S z)) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact tendsto_const_nhds.inner
      (ExpectationGap.CentralSupport.finiteSupport_tendsto_apply hcub ho x)
  have hu : Tendsto (fun F : Finset C => normToWOT S (t F)) atTop
      (@nhds _ (ultraweakTopology S) (normToWOT S z)) :=
    tendsto_ultraweak_of_wot_of_bounded S hw hb
  have hρw : Continuous[ultraweakTopology S, inferInstance]
      (fun t : WOTCarrier S => normToWOT P (ρ (wotToNorm S t))) :=
    @Continuous.comp _ _ _ (ultraweakTopology S) (ultraweakTopology P) inferInstance _ _
      (continuous_ultraweak_to_wot P) hn
  have hc := (@Continuous.tendsto _ _ (ultraweakTopology S) inferInstance _ hρw (normToWOT S z)).comp hu
  have hid (x : S.toStarSubalgebra) : wotToNorm S (normToWOT S x) = x := Subtype.ext rfl
  have hlim : Tendsto (fun F : Finset C => normToWOT P (ρ (t F))) atTop (𝓝 (normToWOT P (ρ z))) := by
    simpa only [Function.comp_def, hid] using hc
  have hcon : Tendsto (fun F : Finset C => normToWOT P (ρ (t F))) atTop (𝓝 (normToWOT P 0)) := by
    simp only [htn]
    exact tendsto_const_nhds
  have hzn : ρ z = 0 := by
    have hz0 := tendsto_nhds_unique hlim hcon
    exact Subtype.ext (congrArg (fun t : WOTCarrier P => ContinuousLinearMapWOT.toCLM t.val) hz0)
  have hcover (v : C) : z.val * v.val = v.val := by
    have h := ExpectationGap.CentralSupport.coverProjection_mul_initial v.property
    simpa only [hvinit v] using h
  have hz_all {a : S.toStarSubalgebra} (ha : ρ a = 0) : z * a = a := by
    let b := (1 - z) * a
    have hbn : ρ b = 0 := by
      change ρ ((1 - z) * a) = 0
      rw [map_mul, ha, mul_zero]
    obtain ⟨q, hq, hqn, hqr⟩ := exists_kernel_range_projection S P ρ hn b hbn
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
    have hl := hz_all (a := a * z) (by rw [map_mul, hzn, mul_zero])
    have hr := hz_all (a := star a * z) (by rw [map_mul, hzn, mul_zero])
    have he : (z * a) * z = z * a := by
      simpa only [star_mul, star_star, hz.isSelfAdjoint.star_eq] using congrArg star hr
    exact he.symm.trans ((mul_assoc _ _ _).trans hl)
  refine ⟨z, hz, hz_comm, hzn, fun a => ⟨fun ha => hz_all ha, ?_⟩⟩
  intro ha
  rw [← ha, map_mul, hzn, zero_mul]

end ExpectationGap.OrdinaryKernelSupport

