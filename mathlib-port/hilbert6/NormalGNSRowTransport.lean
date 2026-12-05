import ConcreteSingleAxisAction
import NormalGNSRange

/-!
# Bounded weak continuity for faithful GNS row induction

The faithful cyclic representation theorem applies to the finite-set
nets used in row multiplication. On arbitrary-index Hilbert sums,
uniform boundedness and continuity of block coefficients suffice for
continuity in the weak operator topology on the entire sum.
-/

noncomputable section

open Filter
open scoped Classical InnerProductSpace Topology

namespace Candidate2NormalGNSRow

open ExpectationGap.ConcreteVectorState Candidate2NormalGNS
open Candidate2SingleAxisAction Candidate2Induced Candidate2BoundedMatrix

variable {I E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra

/-- A bounded net in a concrete von Neumann algebra, convergent in the
ambient WOT, has a WOT-convergent image in the faithful normal cyclic
representation. -/
theorem tendsto_faithful_normal_repr_bounded
    (P : VonNeumannAlgebra E) (π : P.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : P.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology P, inferInstance]
      (fun T : WOTCarrier P => φ (wotToNorm P T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ)
    {D : Type*} {l : Filter D}
    (u : D → P.toStarSubalgebra) (a : P.toStarSubalgebra) (C : ℝ)
    (hb : ∀ d, ‖(u d).val‖ ≤ C) (ha : ‖a.val‖ ≤ C)
    (hu : Tendsto (fun d => ContinuousLinearMapWOT.ofCLM (u d).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM a.val))) :
    Tendsto (fun d => ContinuousLinearMapWOT.ofCLM (π (u d))) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π a))) := by
  let B := {T : WOTCarrier P // ‖T.val.toCLM‖ ≤ C}
  let uB (d : D) : B := ⟨normToWOT P (u d), hb d⟩
  let aB : B := ⟨normToWOT P a, ha⟩
  have ht : Tendsto uB l (𝓝 aB) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hu)
  exact ((continuous_repr_ball P π Ω hπ hcyc φ hφ hvec C).tendsto aB).comp ht

/-- Discharge the actual row convolution transport hypothesis for a
faithful GNS representation of a normal scalar state on a concrete vN
algebra, with the inclusion as the source representation. -/
theorem faithful_normal_repr_preservesBoundedWOT
    (P : VonNeumannAlgebra E) (π : P.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : P.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology P, inferInstance]
      (fun T : WOTCarrier P => φ (wotToNorm P T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ) :
    PreservesBoundedWOT I P.toStarSubalgebra.subtype.toNonUnitalStarAlgHom
      π.toNonUnitalStarAlgHom := by
  intro u a C hb ha hu
  exact tendsto_faithful_normal_repr_bounded P π Ω hπ hcyc φ hφ hvec u a C hb ha hu

omit [CompleteSpace H] in
/-- Full weak coefficients on finite-support vectors are finite sums of
block coefficients. -/
theorem inner_finsupp_eq_sum_blocks (T : Family I H →L[ℂ] Family I H) (x y : I →₀ H) :
    ⟪finsuppInclusion y, T (finsuppInclusion x)⟫_ℂ =
      ∑ i ∈ y.support, ∑ j ∈ x.support, ⟪y i, block T i j (x j)⟫_ℂ := by
  change ⟪∑ i ∈ y.support, lp.single 2 i (y i),
    T (∑ j ∈ x.support, lp.single 2 j (x j))⟫_ℂ = _
  simp only [sum_inner, map_sum, inner_sum, inner_block]
  exact Finset.sum_comm

/-- For uniformly bounded operators on an arbitrary-index Hilbert sum,
weak operator continuity of all blocks gives weak operator continuity
of the whole matrix. -/
theorem continuous_wot_of_continuous_blocks {D : Type*} [TopologicalSpace D]
    (T : D → (Family I H →L[ℂ] Family I H)) (C : ℝ)
    (hb : ∀ d, ‖T d‖ ≤ C)
    (hc : ∀ i j (x y : H), Continuous (fun d => ⟪y, block (T d) i j x⟫_ℂ)) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM (T d)) := by
  apply continuous_on_ball_of_dense_coefficients finsuppInclusion denseRange_finsuppInclusion _ C hb
  intro x y
  change Continuous (fun d => ⟪finsuppInclusion y, (T d) (finsuppInclusion x)⟫_ℂ)
  simp only [inner_finsupp_eq_sum_blocks]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc i j (x j) (y i)

/-- A bounded WOT-continuous family in the source concrete corner
has WOT-continuous image in the faithful normal cyclic representation. -/
theorem continuous_faithful_normal_repr_bounded
    (P : VonNeumannAlgebra E) (π : P.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : P.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology P, inferInstance]
      (fun T : WOTCarrier P => φ (wotToNorm P T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ)
    {D : Type*} [TopologicalSpace D]
    (u : D → P.toStarSubalgebra) (C : ℝ)
    (hb : ∀ d, ‖(u d).val‖ ≤ C)
    (hu : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (u d).val)) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM (π (u d))) := by
  let B := {T : WOTCarrier P // ‖T.val.toCLM‖ ≤ C}
  let uB (d : D) : B := ⟨normToWOT P (u d), hb d⟩
  have ht : Continuous uB := (hu.subtype_mk _).subtype_mk _
  exact (continuous_repr_ball P π Ω hπ hcyc φ hφ hvec C).comp ht

variable {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The faithfully represented partial-row action is weakly continuous
on each uniformly bounded WOT-continuous family of ambient operators.
In particular one can apply this on each ambient operator-norm ball. -/
theorem continuous_concrete_induced_wot_bounded
    (P : VonNeumannAlgebra E) (π : P.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : P.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology P, inferInstance]
      (fun T : WOTCarrier P => φ (wotToNorm P T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ)
    {D : Type*} [TopologicalSpace D] (u : D → K →L[ℂ] K) (C : ℝ)
    (hb : ∀ d, ‖u d‖ ≤ C)
    (hu : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (u d)))
    (v : I → E →L[ℂ] K) (hcontr : ∀ i, ‖v i‖ ≤ 1)
    (a : D → I → I → P.toStarSubalgebra)
    (ha : ∀ d i j, (a d i j).val = Candidate2PartialRow.entry v (u d) i j)
    (T : D → Family I H →L[ℂ] Family I H)
    (hT : ∀ d, ‖T d‖ ≤ C)
    (hentry : ∀ d i j, block (T d) i j = π (a d i j)) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM (T d)) := by
  apply continuous_wot_of_continuous_blocks T C hT
  intro i j x y
  have hsrc : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (a d i j).val) := by
    apply ContinuousLinearMapWOT.continuous_iff.mpr
    intro ξ η
    change Continuous (fun d => ⟪η, (a d i j).val ξ⟫_ℂ)
    simp only [ha, Candidate2PartialRow.entry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact ContinuousLinearMapWOT.continuous_inner_apply hu (v j ξ) (v i η)
  have hdst := continuous_faithful_normal_repr_bounded P π Ω hπ hcyc φ hφ hvec
    (fun d => a d i j) C (fun d => by
      rw [ha]
      exact (Candidate2RowConvolution.norm_entry_le v hcontr _ _ _).trans (hb d)) hsrc
  simp only [hentry]
  exact ContinuousLinearMapWOT.continuous_inner_apply hdst x y

end Candidate2NormalGNSRow

#print axioms Candidate2NormalGNSRow.tendsto_faithful_normal_repr_bounded
#print axioms Candidate2NormalGNSRow.faithful_normal_repr_preservesBoundedWOT
#print axioms Candidate2NormalGNSRow.inner_finsupp_eq_sum_blocks
#print axioms Candidate2NormalGNSRow.continuous_wot_of_continuous_blocks
#print axioms Candidate2NormalGNSRow.continuous_faithful_normal_repr_bounded
#print axioms Candidate2NormalGNSRow.continuous_concrete_induced_wot_bounded
