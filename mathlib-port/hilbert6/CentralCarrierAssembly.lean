import CentralCarrierGluing
import NormalizeNormalExpectation

/-!
# From compatible finite-row maps to an actual normal expectation

Work on a central summand, so that the cut projections converge strongly
to the identity there. The finite maps need bimodularity only for
multipliers supported in a fixed inner cut, once the outer cut contains
it. The final bimodule laws are proved for *all* multipliers. No
countability, faithfulness or bounded-WOT continuity of an unknown
ambient map is assumed.
-/

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Candidate2CentralCarrierAssembly

open Candidate2CentralCarrierGluing
open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations
open ExpectationGap.Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {I H K J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- Compressing a fixed multiplier by selfadjoint strong-identity cutoffs
converges in WOT. Both test vectors are cut; multiplication in WOT is
not asserted to be jointly continuous. -/
theorem tendsto_cut_wot (N : VonNeumannAlgebra K)
    (l : Filter I) (q : I → N.toStarSubalgebra) (hsa : ∀ i, IsSelfAdjoint (q i))
    (hs : ∀ x, Tendsto (fun i => (q i).val x) l (𝓝 x)) (a : N.toStarSubalgebra) :
    Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (cut N (q i) a).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM a.val)) := by
  apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
  intro x y
  change Tendsto (fun i => ⟪y, (cut N (q i) a).val x⟫_ℂ) l (𝓝 ⟪y, a.val x⟫_ℂ)
  simp only [coefficient_cut _ _ _ (hsa _)]
  exact (hs y).inner ((a.val.continuous.tendsto x).comp (hs x))

/-- The same net converges ultraweakly because the cuts do not increase
the norm. This permits passage through normal maps, not just fixed WOT
coefficients. -/
theorem tendsto_cut_uw (N : VonNeumannAlgebra K)
    (l : Filter I) (q : I → N.toStarSubalgebra) (hsa : ∀ i, IsSelfAdjoint (q i))
    (hc : ∀ i, ‖q i‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun i => (q i).val x) l (𝓝 x)) (a : N.toStarSubalgebra) :
    Tendsto (fun i => normToWOT N (cut N (q i) a)) l
      (@nhds _ (ultraweakTopology N) (normToWOT N a)) := by
  let B := {T : WOTCarrier N // ‖T.val.toCLM‖ ≤ ‖a‖}
  have hb (i : I) : ‖cut N (q i) a‖ ≤ ‖a‖ := by
    calc
      _ ≤ ‖q i * a‖ * ‖q i‖ := norm_mul_le _ _
      _ ≤ ‖q i * a‖ := mul_le_of_le_one_right (norm_nonneg _) (hc i)
      _ ≤ ‖q i‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg _) (hc i)
  let ξ : I → B := fun i => ⟨normToWOT N (cut N (q i) a), hb i⟩
  let η : B := ⟨normToWOT N a, le_rfl⟩
  have ht : Tendsto ξ l (𝓝 η) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (tendsto_cut_wot N l q hsa hs a))
  exact (@Continuous.tendsto _ _ inferInstance (ultraweakTopology N) _
    (Candidate2NormalGNS.continuous_ball_to_ultraweak N ‖a‖) η).comp ht

/-- Normal functions agreeing on each inner cut agree on every multiplier. -/
theorem eq_of_agree_on_cuts (N : VonNeumannAlgebra K) (P : VonNeumannAlgebra J)
    (l : Filter I) [l.NeBot] (q : I → N.toStarSubalgebra)
    (hsa : ∀ i, IsSelfAdjoint (q i)) (hc : ∀ i, ‖q i‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun i => (q i).val x) l (𝓝 x))
    {A B : N.toStarSubalgebra → P.toStarSubalgebra}
    (hA : Normal N P A) (hB : Normal N P B)
    (he : ∀ i a, A (cut N (q i) a) = B (cut N (q i) a))
    (a : N.toStarSubalgebra) : A a = B a := by
  have hcA := @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology P)
    inferInstance _ _ (continuous_ultraweak_to_ambient_wot P) hA
  have hcB := @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology P)
    inferInstance _ _ (continuous_ultraweak_to_ambient_wot P) hB
  have ht := tendsto_cut_uw N l q hsa hc hs a
  have h₁ := (@Continuous.tendsto _ _ (ultraweakTopology N) inferInstance _ hcA (normToWOT N a)).comp ht
  have h₂ := (@Continuous.tendsto _ _ (ultraweakTopology N) inferInstance _ hcB (normToWOT N a)).comp ht
  have h₁' : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (B (cut N (q i) a)).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (A a).val)) :=
    h₁.congr' (Eventually.of_forall fun i => congrArg (fun b : P.toStarSubalgebra =>
      ContinuousLinearMapWOT.ofCLM b.val) (he i a))
  apply Subtype.ext
  exact congrArg ContinuousLinearMapWOT.toCLM (tendsto_nhds_unique h₁' h₂)

/-- On the central summand on which the finite rows sum strongly to 1, a
uniformly bounded compatible family of positive normal finite retractions
with the finite supported bimodule identities gives a genuine normal
completely positive bimodule expectation. -/
theorem exists_normal_expectation_of_finite_cuts [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (j : N.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : Normal N M j)
    (q : I → N.toStarSubalgebra) (hsa : ∀ i, IsSelfAdjoint (q i))
    (hcontr : ∀ i, ‖q i‖ ≤ 1)
    (hstrong : ∀ x, Tendsto (fun i => (q i).val x) atTop (𝓝 x))
    (f : I → M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, ‖f i‖ ≤ C)
    (hn : ∀ i, Normal M N (f i))
    (hp : ∀ i X, 0 ≤ X → 0 ≤ f i X)
    (hcompat : ∀ i k, i ≤ k → ∀ X, cut N (q i) (f k X) = f i X)
    (hfix : ∀ i a, f i (j a) = cut N (q i) a)
    (hL : ∀ i k, i ≤ k → ∀ a X,
      f k (j (cut N (q i) a) * X) = cut N (q i) a * f k X)
    (hR : ∀ i k, i ≤ k → ∀ a X,
      f k (X * j (cut N (q i) a)) = f k X * cut N (q i) a) :
    ∃ F : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra,
      IsExpectation j F ∧ Normal M N F ∧ (∀ i X, cut N (q i) (F X) = f i X) := by
  let idK := ContinuousLinearMap.id ℂ K
  have hid (i : I) (X : M.toStarSubalgebra) :
      idK.adjoint.comp ((f i X).val.comp idK) = (f i X).val := by rw [show idK = ContinuousLinearMap.id ℂ K from rfl, adjoint_id]; rfl
  obtain ⟨F, _, hF, hpos, hcuts, u, hule, hlim⟩ :=
    exists_normal_gluing M N q idK hsa hstrong f C hC hb hn hp hid hcompat
  have hfixF (a : N.toStarSubalgebra) : F (j a) = a := by
    have h₁ := (hlim (j a)).congr' (Eventually.of_forall fun i =>
      congrArg (fun n : N.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM n.val) (hfix i a))
    have h₂ := (tendsto_cut_wot N atTop q hsa hstrong a).mono_left hule
    exact Subtype.ext (congrArg ContinuousLinearMapWOT.toCLM (tendsto_nhds_unique h₁ h₂))
  have hleft (i : I) (a : N.toStarSubalgebra) (X : M.toStarSubalgebra) :
      F (j (cut N (q i) a) * X) = cut N (q i) a * F X := by
    let b := cut N (q i) a
    have h₁ := (hlim (j b * X)).congr' ((show ∀ᶠ k in (u : Filter I), i ≤ k from hule (eventually_ge_atTop i)).mono fun k hk =>
      congrArg (fun n : N.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM n.val) (hL i k hk a X))
    have h₂ := (hlim X).const_mul (ContinuousLinearMapWOT.ofCLM b.val)
    exact Subtype.ext (congrArg ContinuousLinearMapWOT.toCLM (tendsto_nhds_unique h₁ h₂))
  have hright (i : I) (a : N.toStarSubalgebra) (X : M.toStarSubalgebra) :
      F (X * j (cut N (q i) a)) = F X * cut N (q i) a := by
    let b := cut N (q i) a
    have h₁ := (hlim (X * j b)).congr' ((show ∀ᶠ k in (u : Filter I), i ≤ k from hule (eventually_ge_atTop i)).mono fun k hk =>
      congrArg (fun n : N.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM n.val) (hR i k hk a X))
    have h₂ := (hlim X).mul_const (ContinuousLinearMapWOT.ofCLM b.val)
    exact Subtype.ext (congrArg ContinuousLinearMapWOT.toCLM (tendsto_nhds_unique h₁ h₂))
  have hLall (a : N.toStarSubalgebra) (X : M.toStarSubalgebra) : F (j a * X) = a * F X := by
    apply eq_of_agree_on_cuts N N atTop q hsa hcontr hstrong
      (A := fun b => F (j b * X)) (B := fun b => b * F X)
    · exact @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M)
        (ultraweakTopology N) _ _ hF
        (@Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M)
          (ultraweakTopology M) _ _ (continuous_ultraweak_mul_right M X) hj)
    · exact continuous_ultraweak_mul_right N (F X)
    · exact fun i b => hleft i b X
  have hRall (a : N.toStarSubalgebra) (X : M.toStarSubalgebra) : F (X * j a) = F X * a := by
    apply eq_of_agree_on_cuts N N atTop q hsa hcontr hstrong
      (A := fun b => F (X * j b)) (B := fun b => F X * b)
    · exact @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M)
        (ultraweakTopology N) _ _ hF
        (@Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M)
          (ultraweakTopology M) _ _ (continuous_ultraweak_mul_left M X) hj)
    · exact continuous_ultraweak_mul_left N (F X)
    · exact fun i b => hright i b X
  exact ⟨F, ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule j F hpos hLall hRall,
    hfixF, hLall, hRall⟩, hF, hcuts⟩

end Candidate2CentralCarrierAssembly

#print axioms Candidate2CentralCarrierAssembly.tendsto_cut_wot
#print axioms Candidate2CentralCarrierAssembly.tendsto_cut_uw
#print axioms Candidate2CentralCarrierAssembly.eq_of_agree_on_cuts
#print axioms Candidate2CentralCarrierAssembly.exists_normal_expectation_of_finite_cuts
