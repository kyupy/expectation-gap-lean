import NormalAveragingUniform
import Mathlib.Algebra.Star.Orthogonal

/-!
# Scalar additivity of a WOT limit of normal right averages

Uniform scalar decay survives pointwise WOT clustering because the
approximating operators are eventually norm bounded at each input.
Closed scalar inequalities can then be carried through the concrete
ultraweak coefficient test. The finite residual net of a projection sum
gives complete additivity of the scalar pullback. The converse from
complete additivity of bounded functionals to ultraweak continuity is
not proved here.
-/

noncomputable section

open Filter
open scoped Topology BigOperators InnerProductSpace

namespace ExpectationGap.NormalAveragingLimit

open ExpectationGap.ConcreteVectorState
open ExpectationGap.DecreasingEffects
open ExpectationGap.NormalAveragingUniform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N P : VonNeumannAlgebra H}

/-- A fixed closed scalar-norm inequality passes to a WOT cluster point
if the approximating operators are eventually norm bounded. -/
theorem scalar_norm_le_of_mapClusterPt {β : Type*} {l : Filter β} (P : VonNeumannAlgebra H)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology P, inferInstance] (fun X : WOTCarrier P => ψ X.val.toCLM))
    {f : β → WOTCarrier P} {X : WOTCarrier P} (hcl : MapClusterPt X l f)
    {B c : ℝ} (hcap : ∀ᶠ b in l, ‖(f b).val.toCLM‖ ≤ B)
    (hc : ∀ᶠ b in l, ‖ψ (f b).val.toCLM‖ ≤ c) : ‖ψ X.val.toCLM‖ ≤ c := by
  let F := 𝓝 X ⊓ map f l
  have : F.NeBot := hcl
  have hF : F ≤ map f l := inf_le_right
  have hw : Tendsto (id : WOTCarrier P → WOTCarrier P) F (𝓝 X) :=
    tendsto_id'.mpr inf_le_left
  have hb : ∀ᶠ U in F, ‖U.val.toCLM‖ ≤ B :=
    (eventually_map.mpr hcap).filter_mono hF
  have hu := tendsto_ultraweak_of_wot_of_bounded P hw hb
  have hs : Tendsto (fun U : WOTCarrier P => ψ U.val.toCLM) F (𝓝 (ψ X.val.toCLM)) :=
    (@Continuous.tendsto _ _ (ultraweakTopology P) inferInstance _ hψ X).comp hu
  exact le_of_tendsto hs.norm ((eventually_map.mpr hc).filter_mono hF)

/-- Pointwise cluster data for one family of approximate right averages.
Only eventual norm boundedness at each fixed input is used. -/
structure ClusterOfAverages {β : Type*} (l : Filter β) (hPN : P ≤ N)
    (q R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) where
  column : β → FiniteColumn P
  cluster : ∀ x, MapClusterPt (normToWOT P (R x)) l
    (fun b => normToWOT P (average hPN q (column b) x))
  bound : ∀ x, ∃ B : ℝ, ∀ᶠ b in l, ‖(average hPN q (column b) x).val‖ ≤ B

/-- The usual pointwise-WOT convergent-subnet description provides cluster data. -/
def clusterOfTendsto {β : Type*} {l : Filter β} [l.NeBot] {hPN : P ≤ N}
    (q R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (a : β → FiniteColumn P)
    (hlim : ∀ x, Tendsto (fun b => normToWOT P (average hPN q (a b) x)) l (𝓝 (normToWOT P (R x))))
    (hbound : ∀ x, ∃ B : ℝ, ∀ᶠ b in l, ‖(average hPN q (a b) x).val‖ ≤ B) :
    ClusterOfAverages l hPN q R where
  column := a
  cluster x := ClusterPt.of_le_nhds (hlim x)
  bound := hbound

/-- Decay against every indicated scalar test survives pointwise WOT clustering
of the finite-column averages. -/
theorem tendsto_scalar_cluster_zero {β ι : Type*} [Preorder ι] {la : Filter β} {l : Filter ι}
    (htail : ∀ i, ∀ᶠ j in l, i ≤ j) (hPN : P ≤ N)
    (q R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X))))
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C)
    (hR : ClusterOfAverages la hPN q R)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology P, inferInstance] (fun X : WOTCarrier P => ψ X.val.toCLM))
    (e : ι → N.toStarSubalgebra) (he : Antitone e) (he1 : ∀ i, e i ≤ 1)
    (hglb : IsGLB (Set.range e) 0) :
    Tendsto (fun i => ψ (R (e i)).val) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hsmall := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_average_zero htail hPN q hq hC hrow ψ hψ e he he1 hglb)
    (ε / 2) (half_pos hε)
  filter_upwards [hsmall] with i hi
  obtain ⟨B, hB⟩ := hR.bound (e i)
  have hs : ∀ᶠ b in la, ‖ψ (average hPN q (hR.column b) (e i)).val‖ ≤ ε / 2 :=
    Eventually.of_forall fun b => by
      simpa only [dist_zero_left] using (hi (hR.column b)).le
  rw [dist_zero_right]
  exact (scalar_norm_le_of_mapClusterPt P ψ hψ (hR.cluster (e i)) hB hs).trans_lt (half_lt_self hε)


/-- The same decay holds in the target's concrete ultraweak topology on
decreasing effects. This still does not identify the global continuity of
the limit map: the statement is restricted to these input nets. -/
theorem tendsto_cluster_ultraweak_zero {β ι : Type*} [Preorder ι] {la : Filter β} {l : Filter ι}
    (htail : ∀ i, ∀ᶠ j in l, i ≤ j) (hPN : P ≤ N)
    (q R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X))))
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C)
    (hR : ClusterOfAverages la hPN q R)
    (e : ι → N.toStarSubalgebra) (he : Antitone e) (he1 : ∀ i, e i ≤ 1)
    (hglb : IsGLB (Set.range e) 0) :
    Tendsto (fun i => normToWOT P (R (e i))) l (@nhds _ (ultraweakTopology P) (normToWOT P 0)) := by
  have hw : Tendsto (fun i => normToWOT P (R (e i))) l (𝓝 (normToWOT P 0)) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    change Tendsto (fun i => ⟪y, (R (e i)).val x⟫_ℂ) l (𝓝 ⟪y, (0 : H →L[ℂ] H) x⟫_ℂ)
    rw [zero_apply, inner_zero_right]
    exact tendsto_scalar_cluster_zero htail hPN q R hq hC hrow hR
      (vectorTest x y) (continuous_ultraweak_vectorTest P x y) e he he1 hglb
  refine tendsto_ultraweak_of_wot_of_bounded P (r := ‖R‖) hw (Eventually.of_forall fun i => ?_)
  have hli : 0 ≤ (e i).val := hglb.1 (Set.mem_range_self i)
  have hui : (e i).val ≤ (1 : H →L[ℂ] H) := he1 i
  have hn : ‖e i‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hui hli).trans ContinuousLinearMap.norm_id_le
  exact (R.le_opNorm (e i)).trans (mul_le_of_le_one_right (norm_nonneg R) hn)

/-- Pull a bounded scalar functional back along the represented output of `R`. -/
def scalarPullback (R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) : N.toStarSubalgebra →L[ℂ] ℂ :=
  ψ.comp ((⟨P.toStarSubalgebra.subtype.toLinearMap, continuous_subtype_val⟩ :
    P.toStarSubalgebra →L[ℂ] (H →L[ℂ] H)).comp R)

@[simp] theorem scalarPullback_apply (R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ) (x : N.toStarSubalgebra) :
    scalarPullback R ψ x = ψ (R x).val := rfl

/-- The finite sum of a family of represented positive operators. -/
def finiteSum {I : Type*} (p : I → N.toStarSubalgebra) (s : Finset I) :
    N.toStarSubalgebra :=
  ∑ i ∈ s, p i

theorem finiteSum_val {I : Type*} (p : I → N.toStarSubalgebra) (s : Finset I) :
    (finiteSum p s).val = ∑ i ∈ s, (p i).val := by
  change N.toStarSubalgebra.subtype (∑ i ∈ s, p i) = _
  rw [map_sum]
  rfl

/-- The residual after the indicated finite partial sum. -/
def residue {I : Type*} (p : I → N.toStarSubalgebra) (pTotal : N.toStarSubalgebra)
    (s : Finset I) : N.toStarSubalgebra :=
  pTotal - finiteSum p s

/-- The least upper bound condition on the finite sums supplies all the
residual hypotheses for monotone convergence. No countability is needed. -/
theorem residue_conditions_of_isLUB {I : Type*} (p : I → N.toStarSubalgebra)
    (pTotal : N.toStarSubalgebra) (hp : ∀ i, 0 ≤ p i) (hTotal : pTotal ≤ 1)
    (hlub : IsLUB (Set.range (finiteSum p)) pTotal) :
    Antitone (residue p pTotal) ∧ (∀ s, residue p pTotal s ≤ 1) ∧
      IsGLB (Set.range (residue p pTotal)) 0 := by
  have hSum0 (s : Finset I) : 0 ≤ (finiteSum p s).val := by
    rw [finiteSum_val]
    exact Finset.sum_nonneg (fun i _ => hp i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hst
    change pTotal.val - (finiteSum p t).val ≤ pTotal.val - (finiteSum p s).val
    apply sub_le_sub_left
    rw [finiteSum_val, finiteSum_val]
    exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => hp i)
  · intro s
    change pTotal.val - (finiteSum p s).val ≤ (1 : H →L[ℂ] H)
    exact (sub_le_self _ (hSum0 s)).trans hTotal
  · rintro _ ⟨s, rfl⟩
    change 0 ≤ pTotal.val - (finiteSum p s).val
    exact sub_nonneg.mpr (hlub.1 (Set.mem_range_self s))
  · intro z hz
    have hzUpper : pTotal - z ∈ upperBounds (Set.range (finiteSum p)) := by
      rintro _ ⟨s, rfl⟩
      change (finiteSum p s).val ≤ pTotal.val - z.val
      exact le_sub_comm.mp (show z.val ≤ pTotal.val - (finiteSum p s).val from
        hz (Set.mem_range_self s))
    have h : pTotal.val ≤ pTotal.val - z.val := hlub.2 hzUpper
    have hz0 : z.val ≤ pTotal.val - pTotal.val := le_sub_comm.mp h
    exact (by simpa only [sub_self] using hz0 : z.val ≤ 0)

/-- Vanishing on the finite residual net yields an unconditional scalar sum. -/
theorem hasSum_of_residue_decay {I : Type*} (p : I → N.toStarSubalgebra)
    (pTotal : N.toStarSubalgebra) (γ : N.toStarSubalgebra →L[ℂ] ℂ)
    (hdecay : Tendsto (fun s => γ (residue p pTotal s)) atTop (𝓝 0)) :
    HasSum (fun i => γ (p i)) (γ pTotal) := by
  change Tendsto (fun s : Finset I => ∑ i ∈ s, γ (p i)) atTop (𝓝 (γ pTotal))
  simpa only [residue, finiteSum, map_sub, sub_sub_cancel, map_sum, sub_zero] using
    hdecay.const_sub (γ pTotal)

/-- In particular, there is complete additivity on an arbitrary projection
family whose sum is the least upper bound of its finite sums. For an
orthogonal family this is the usual order description of its sum. -/
theorem hasSum_projectionFamily_of_cluster {β I : Type*} {la : Filter β} (hPN : P ≤ N)
    (q R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X))))
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C)
    (hR : ClusterOfAverages la hPN q R)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology P, inferInstance] (fun X : WOTCarrier P => ψ X.val.toCLM))
    (p : I → N.toStarSubalgebra) (pTotal : N.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (p i).val) (hTotal : IsStarProjection pTotal.val)
    (hlub : IsLUB (Set.range (finiteSum p)) pTotal) :
    HasSum (fun i => ψ (R (p i)).val) (ψ (R pTotal).val) := by
  have h1 : pTotal ≤ 1 := sub_nonneg.mp hTotal.one_sub.nonneg
  obtain ⟨ha, hu, hg⟩ := residue_conditions_of_isLUB p pTotal (fun i => (hp i).nonneg) h1 hlub
  exact hasSum_of_residue_decay p pTotal (scalarPullback R ψ)
    (tendsto_scalar_cluster_zero eventually_ge_atTop hPN q R hq hC hrow hR ψ hψ _ ha hu hg)

/-- In the concrete algebra, the least upper bound of finite sums of an
arbitrary orthogonal projection family exists in the effect interval. -/
theorem exists_orthogonal_finiteSum_isLUB {I : Type*} (p : I → N.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (p i).val)
    (hOrth : Pairwise (fun i j => IsStarOrtho (p i).val (p j).val)) :
    ∃ total : N.toStarSubalgebra, 0 ≤ total ∧ total ≤ 1 ∧ IsLUB (Set.range (finiteSum p)) total := by
  let X (s : Finset I) := ContinuousLinearMapWOT.ofCLM (finiteSum p s).val
  let E := {T : H →WOT[ℂ] H | T.toCLM ∈ N ∧ 0 ≤ T.toCLM ∧ T.toCLM ≤ 1}
  have hE : IsCompact E := ExpectationGapWOT.isCompact_vonNeumann_Icc_zero N 1
  have hX (s : Finset I) : X s ∈ E := by
    have hproj : IsStarProjection (finiteSum p s).val := by
      rw [finiteSum_val]
      exact IsStarProjection.sum (fun i _ => hp i) (fun _ _ _ _ h => hOrth h)
    exact ⟨(finiteSum p s).property, hproj.nonneg, sub_nonneg.mp hproj.one_sub.nonneg⟩
  have hmap : map X (atTop : Filter (Finset I)) ≤ 𝓟 E :=
    le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hX))
  obtain ⟨T, hT, hc⟩ := hE.exists_mapClusterPt hmap
  let total : N.toStarSubalgebra := ⟨T.toCLM, hT.1⟩
  refine ⟨total, hT.2.1, hT.2.2, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    have he : ∀ᶠ t in (atTop : Filter (Finset I)), (finiteSum p s).val ≤ (finiteSum p t).val :=
      (eventually_ge_atTop s).mono fun t hst => by
        rw [finiteSum_val, finiteSum_val]
        exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => (hp i).nonneg)
    exact (isClosed_operator_ge (finiteSum p s).val).mem_of_mapClusterPt hc he
  · intro z hz
    exact (isClosed_operator_le z.val).mem_of_mapClusterPt hc
      (Eventually.of_forall fun s => hz (Set.mem_range_self s))

/-- For an arbitrary orthogonal projection family, the scalar pullback
of the limit sums unconditionally to its value at the represented supremum. -/
theorem exists_hasSum_orthogonal_of_cluster {β I : Type*} {la : Filter β} (hPN : P ≤ N)
    (q R : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X))))
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C)
    (hR : ClusterOfAverages la hPN q R)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology P, inferInstance] (fun X : WOTCarrier P => ψ X.val.toCLM))
    (p : I → N.toStarSubalgebra) (hp : ∀ i, IsStarProjection (p i).val)
    (hOrth : Pairwise (fun i j => IsStarOrtho (p i).val (p j).val)) :
    ∃ total : N.toStarSubalgebra, IsLUB (Set.range (finiteSum p)) total ∧
      HasSum (fun i => ψ (R (p i)).val) (ψ (R total).val) := by
  obtain ⟨total, -, h1, hlub⟩ := exists_orthogonal_finiteSum_isLUB p hp hOrth
  obtain ⟨ha, hu, hg⟩ := residue_conditions_of_isLUB p total (fun i => (hp i).nonneg) h1 hlub
  exact ⟨total, hlub, hasSum_of_residue_decay p total (scalarPullback R ψ)
    (tendsto_scalar_cluster_zero eventually_ge_atTop hPN q R hq hC hrow hR ψ hψ _ ha hu hg)⟩

end ExpectationGap.NormalAveragingLimit
