import CentralCarrierNormality
import CompactPointwiseOperatorMaps

/-!
# Gluing compatible finite normal compressions

A norm-bounded family of positive normal maps whose finite compressions
agree has a positive *normal* bounded linear limit. Normality does not
follow from compactness; it is deduced separately from exact stabilization
under each fixed cut and strong convergence of the cuts.
-/

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace Candidate2CentralCarrierGluing

open ExpectationGap.ConcreteVectorState ExpectationGap.PointwiseWOT
open Candidate2BoundedWOTScalar Candidate2CentralCarrierNormality

variable {I H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev Normal (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (f : M.toStarSubalgebra → N.toStarSubalgebra) : Prop :=
  Continuous[ultraweakTopology M, ultraweakTopology N]
    (fun X : WOTCarrier M => normToWOT N (f (wotToNorm M X)))

/-- A single ultrafilter captures a genuine norm-bounded linear map on the
original domain, not a coordinatewise selection depending on the test. -/
theorem exists_joint_map (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (f : I → M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, ‖f i‖ ≤ C)
    (l : Filter I) [l.NeBot] :
    ∃ F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra, ‖F‖ ≤ C ∧
      ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧
        ∀ X, Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i X).val) (u : Filter I)
          (𝓝 (ContinuousLinearMapWOT.ofCLM (F X).val)) := by
  let u := Ultrafilter.of l
  let g i := ofBoundedLinearMap N (f i)
  have hm : pointwiseBall N C ∈ Ultrafilter.map g u :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun i =>
      (mem_pointwiseBall_iff hC).mpr ⟨f i, hb i, rfl⟩)
  obtain ⟨g₀, hg₀, hlim⟩ := (isCompact_pointwiseBall N C).ultrafilter_le_nhds' _ hm
  obtain ⟨F, hF, rfl⟩ := (mem_pointwiseBall_iff hC).mp hg₀
  refine ⟨F, hF, u, Ultrafilter.of_le l, ?_⟩
  exact tendsto_pi_nhds.mp hlim

/-- The finite cut is genuine multiplication in the target algebra. -/
def cut (N : VonNeumannAlgebra K) (q a : N.toStarSubalgebra) : N.toStarSubalgebra :=
  q * a * q

theorem coefficient_cut (N : VonNeumannAlgebra K) (q a : N.toStarSubalgebra)
    (hq : IsSelfAdjoint q) (x y : K) :
    ⟪y, (cut N q a).val x⟫_ℂ = ⟪q.val y, a.val (q.val x)⟫_ℂ := by
  have hqa : q.val.adjoint = q.val := congrArg Subtype.val hq.star_eq
  change ⟪y, q.val (a.val (q.val x))⟫_ℂ = _
  calc
    _ = ⟪q.val.adjoint y, a.val (q.val x)⟫_ℂ := (q.val.adjoint_inner_left _ _).symm
    _ = _ := by rw [hqa]

/-- Assemble the bounded map, its positivity, exact finite compressions,
joint WOT convergence and its full ultraweak continuity. The support
projection may be proper (the actual candidate is insensitive to the
complement whenever all finite maps are). -/
theorem exists_normal_gluing [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (q : I → N.toStarSubalgebra) (z : K →L[ℂ] K)
    (hq : ∀ i, IsSelfAdjoint (q i))
    (hstrong : ∀ x, Tendsto (fun i => (q i).val x) atTop (𝓝 (z x)))
    (f : I → M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, ‖f i‖ ≤ C)
    (hn : ∀ i, Normal M N (f i))
    (hp : ∀ i X, 0 ≤ X → 0 ≤ (f i X).val)
    (hz : ∀ i X, z.adjoint.comp ((f i X).val.comp z) = (f i X).val)
    (hcompat : ∀ i k, i ≤ k → ∀ X, cut N (q i) (f k X) = f i X) :
    ∃ F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra,
      ‖F‖ ≤ C ∧ Normal M N F ∧
      (∀ X, 0 ≤ X → 0 ≤ (F X).val) ∧
      (∀ i X, cut N (q i) (F X) = f i X) ∧
      ∃ u : Ultrafilter I, (u : Filter I) ≤ atTop ∧
        ∀ X, Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i X).val) (u : Filter I)
          (𝓝 (ContinuousLinearMapWOT.ofCLM (F X).val)) := by
  obtain ⟨F, hF, u, hule, hlim⟩ := exists_joint_map M N f C hC hb atTop
  have coeff (X : M.toStarSubalgebra) (x y : K) :
      Tendsto (fun i => ⟪y, (f i X).val x⟫_ℂ) (u : Filter I)
        (𝓝 ⟪y, (F X).val x⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hlim X) x y
  have hcut (i : I) (X : M.toStarSubalgebra) : cut N (q i) (F X) = f i X := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [coefficient_cut N _ _ (hq i)]
    apply tendsto_nhds_unique (coeff X ((q i).val x) ((q i).val y))
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hule (eventually_ge_atTop i)] with k hk
    change ⟪y, (f i X).val x⟫_ℂ = _
    rw [← hcompat i k hk X, coefficient_cut N _ _ (hq i)]
  have hsupp (X : M.toStarSubalgebra) : z.adjoint.comp ((F X).val.comp z) = (F X).val := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change ⟪y, z.adjoint ((F X).val (z x))⟫_ℂ = _
    rw [adjoint_inner_right]
    apply tendsto_nhds_unique (coeff X (z x) (z y))
    apply (coeff X x y).congr'
    filter_upwards with i
    calc
      _ = ⟪y, (z.adjoint.comp ((f i X).val.comp z)) x⟫_ℂ :=
        congrArg (fun T : K →L[ℂ] K => ⟪y, T x⟫_ℂ) (hz i X).symm
      _ = _ := z.adjoint_inner_right _ _
  refine ⟨F, hF, ?_, ?_, hcut, u, hule, hlim⟩
  · apply normal_of_resolving_cuts M N F atTop
      (fun i x => (q i).val x) z hstrong hsupp
    intro i x y
    have h1 := @Continuous.comp _ _ _ inferInstance (ultraweakTopology M)
      (ultraweakTopology N) _ _ (hn i) (Candidate2NormalGNS.continuous_ball_to_ultraweak M 1)
    have h2 := @Continuous.comp _ _ _ inferInstance (ultraweakTopology N)
      inferInstance _ _ (continuous_ultraweak_to_ambient_wot N) h1
    have h3 := ContinuousLinearMapWOT.continuous_inner_apply h2 x y
    simpa only [← coefficient_cut N _ _ (hq i), hcut] using
      (show Continuous (fun X : UnitBall M => ⟪y, (f i (wotToNorm M X.val)).val x⟫_ℂ) from h3)
  · intro X hX
    exact ExpectationGapWOT.isClosed_nonnegative.mem_of_tendsto (hlim X)
      (Eventually.of_forall (fun i => hp i X hX))

end Candidate2CentralCarrierGluing

#print axioms Candidate2CentralCarrierGluing.exists_joint_map
#print axioms Candidate2CentralCarrierGluing.coefficient_cut
#print axioms Candidate2CentralCarrierGluing.exists_normal_gluing
