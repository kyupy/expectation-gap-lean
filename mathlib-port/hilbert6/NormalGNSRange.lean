import WOTCompact
import UltraweakOperations
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Faithful cyclic representations of concrete von Neumann algebras

A normal scalar coefficient on a cyclic vector gives continuity of the
representation on every operator-norm ball. Compactness then makes the
represented balls WOT closed. The range lemma explicitly identifies
the remaining bounded density hypothesis.
-/

noncomputable section
open Filter Set Topology
open scoped InnerProductSpace

namespace Candidate2NormalGNS
open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra

/-- The inclusion of a concrete norm ball with the WOT topology into the same
carrier with the ultraweak topology is continuous. -/
theorem continuous_ball_to_ultraweak (M : VonNeumannAlgebra K) (r : ℝ) :
    Continuous[inferInstance, ultraweakTopology M]
      (fun T : {T : WOTCarrier M // ‖T.val.toCLM‖ ≤ r} => T.val) := by
  apply (continuous_ultraweak_rng_iff M).mpr
  intro x y
  have hs : Summable fun n => ‖x.val n‖ * ‖y.val n‖ := by
    refine Summable.of_norm_bounded ((x.property.add y.property).div_const 2) fun n => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      le_div_iff₀ zero_lt_two]
    nlinarith [sq_nonneg (‖x.val n‖ - ‖y.val n‖)]
  apply (ExpectationGapWOT.continuousOn_tsum_coefficients x.val y.val hs r).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
  exact fun T => T.property

/-- Bounded WOT continuity from a dense family of coefficients. The graph into the
compact target ball is cut out by closed equalities on the dense family. -/
theorem continuous_on_ball_of_dense_coefficients {D X : Type*} [TopologicalSpace X]
    (v : D → H) (hv : DenseRange v) (f : X → H →WOT[ℂ] H)
    (r : ℝ) (hbd : ∀ x, ‖(f x).toCLM‖ ≤ r)
    (hcoeff : ∀ a b, Continuous fun x => ⟪v b, f x (v a)⟫_ℂ) :
    Continuous f := by
  let B := {T : H →WOT[ℂ] H | ‖T.toCLM‖ ≤ r}
  let : CompactSpace B := isCompact_iff_compactSpace.mp (ExpectationGapWOT.isCompact_opNorm_le r)
  let g : X → B := fun x => ⟨f x, hbd x⟩
  have hEq : g.graph = ⋂ a, ⋂ b, {p : X × B |
      ⟪v b, p.2.val (v a)⟫_ℂ = ⟪v b, f p.1 (v a)⟫_ℂ} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    change g p.1 = p.2 ↔ _
    constructor
    · intro he a b
      rw [← he]
    · intro h
      apply Subtype.ext
      apply ContinuousLinearMapWOT.toCLM_injective
      change (f p.1).toCLM = p.2.val.toCLM
      apply ContinuousLinearMap.ext
      intro x
      have he : ((f p.1).toCLM : H → H) = (p.2.val.toCLM : H → H) := by
        apply hv.equalizer (f p.1).toCLM.continuous p.2.val.toCLM.continuous
        funext a
        apply ext_inner_left ℂ
        intro y
        have hy : (fun y : H => ⟪y, f p.1 (v a)⟫_ℂ) = (fun y : H => ⟪y, p.2.val (v a)⟫_ℂ) :=
          hv.equalizer (continuous_id.inner continuous_const)
            (continuous_id.inner continuous_const) (funext fun b => (h a b).symm)
        exact congrFun hy y
      exact congrFun he x
  have hg : Continuous g := by
    apply continuous_of_isClosed_graph
    rw [hEq]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq ?_
      ((hcoeff a b).comp continuous_fst)
    exact ContinuousLinearMapWOT.continuous_inner_apply
      (continuous_subtype_val.comp continuous_snd) (v a) (v b)
  exact continuous_subtype_val.comp hg

variable (M : VonNeumannAlgebra K) (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A faithful cyclic representation of a normal state is WOT continuous on each
norm ball, from the values of the actual scalar state on fixed sandwiches. -/
theorem continuous_repr_ball (Ω : H)
    (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : M.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology M, inferInstance]
      (fun T : WOTCarrier M => φ (wotToNorm M T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ) (r : ℝ) :
    Continuous (fun T : {T : WOTCarrier M // ‖T.val.toCLM‖ ≤ r} =>
      ContinuousLinearMapWOT.ofCLM (π (wotToNorm M T.val))) := by
  let U := {T : WOTCarrier M // ‖T.val.toCLM‖ ≤ r}
  apply continuous_on_ball_of_dense_coefficients (fun a => π a Ω) hcyc (r := r)
  · intro T
    change ‖π (wotToNorm M (T : U).val)‖ ≤ r
    rw [NonUnitalStarAlgHom.norm_map π hπ]
    exact T.property
  · intro a b
    have hc := @Continuous.comp _ _ _ inferInstance (ultraweakTopology M) inferInstance
      _ _ hφ
      (@Continuous.comp _ _ _ inferInstance (ultraweakTopology M) (ultraweakTopology M) _ _
        (continuous_ultraweak_mul_left M (star b))
        (@Continuous.comp _ _ _ inferInstance (ultraweakTopology M) (ultraweakTopology M) _ _
          (continuous_ultraweak_mul_right M a) (continuous_ball_to_ultraweak M r)))
    convert hc using 1
    ext T
    change ⟪π b Ω, π (wotToNorm M T.val) (π a Ω)⟫_ℂ = φ (star b * (wotToNorm M T.val * a))
    rw [hvec, map_mul, map_star, map_mul, ContinuousLinearMap.star_eq_adjoint]
    change _ = ⟪Ω, (π b).adjoint (π (wotToNorm M T.val) (π a Ω))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]

/-- The image of the source r-ball, read as the r-ball in the represented
range using faithfulness, is compact in the ambient WOT. -/
theorem isCompact_repr_ball (Ω : H)
    (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : M.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology M, inferInstance]
      (fun T : WOTCarrier M => φ (wotToNorm M T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ) (r : ℝ) :
    IsCompact {T : H →WOT[ℂ] H | T.toCLM ∈ Set.range π ∧ ‖T.toCLM‖ ≤ r} := by
  let U := {T : WOTCarrier M // ‖T.val.toCLM‖ ≤ r}
  have hsrc : IsCompact {T : K →WOT[ℂ] K | T.toCLM ∈ M ∧ ‖T.toCLM‖ ≤ r} := by
    simpa only [ContinuousLinearMapWOT.toCLM_zero, sub_zero] using
      ExpectationGapWOT.isCompact_vonNeumann_ball M 0 r
  have hU : CompactSpace U := by
    apply isCompact_univ_iff.mp
    let f : U → K →WOT[ℂ] K := fun t => t.val.val
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    apply (hf.isCompact_iff).mpr
    convert hsrc using 1
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.val.property,y.property⟩
    · rintro ⟨hx,hn⟩
      exact ⟨⟨⟨x,hx⟩,hn⟩,mem_univ _,rfl⟩
  let : CompactSpace U := hU
  have himg := isCompact_range (continuous_repr_ball M π Ω hπ hcyc φ hφ hvec r)
  convert himg using 1
  ext T
  constructor
  · rintro ⟨⟨x,hx⟩, hn⟩
    refine ⟨⟨normToWOT M x, ?_⟩, ContinuousLinearMapWOT.toCLM_injective hx⟩
    change ‖x‖ ≤ r
    rw [← NonUnitalStarAlgHom.norm_map π hπ, hx]
    exact hn
  · rintro ⟨x,rfl⟩
    refine ⟨⟨_,rfl⟩, ?_⟩
    change ‖π (wotToNorm M x.val)‖ ≤ r
    rw [NonUnitalStarAlgHom.norm_map π hπ]
    exact x.property

/-- The bounded form of bicommutant density is precisely what is needed.
A claim about convergence of unrestricted weak-operator nets would not suffice. -/
theorem bicommutant_eq_range_of_bounded_density (Ω : H)
    (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : M.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology M, inferInstance]
      (fun T : WOTCarrier M => φ (wotToNorm M T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ)
    (hden : ∀ T : H →WOT[ℂ] H, T.toCLM ∈ Set.centralizer (Set.centralizer (Set.range π)) →
      T ∈ closure {A : H →WOT[ℂ] H | A.toCLM ∈ Set.range π ∧ ‖A.toCLM‖ ≤ ‖T.toCLM‖}) :
    Set.centralizer (Set.centralizer (Set.range π)) = Set.range π := by
  apply Set.Subset.antisymm _ Set.subset_centralizer_centralizer
  intro A hA
  have hclosed := (isCompact_repr_ball M π Ω hπ hcyc φ hφ hvec ‖A‖).isClosed
  exact (hclosed.closure_eq ▸ hden (ContinuousLinearMapWOT.ofCLM A) hA).1

end Candidate2NormalGNS

#print axioms Candidate2NormalGNS.continuous_ball_to_ultraweak
#print axioms Candidate2NormalGNS.continuous_on_ball_of_dense_coefficients
#print axioms Candidate2NormalGNS.continuous_repr_ball
#print axioms Candidate2NormalGNS.isCompact_repr_ball
#print axioms Candidate2NormalGNS.bicommutant_eq_range_of_bounded_density
