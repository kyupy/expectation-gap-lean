import TwoSidedFloorTransfer
import OneSidedInclusionAverage
import NormalAveragingLimit
import UltraweakOperations

/-!
# One universal right-column filter suffices for two-sided averaging

The second right average is taken on the star-conjugate of the first
right limit. The same filter is kept, so its two successive limits meet
the triangular floor hypothesis exactly. The bimodule and spatial matrix
floor conclusions do not assert ultraweak continuity.
-/

open Filter
open scoped Topology BigOperators CStarAlgebra

namespace ExpectationGap.TwoSidedUniversalAverage

open ColumnAveraging ColumnOrbit PointwiseWOT TwoSidedFloor Candidate2Hermitian
open ConcreteVectorState UltraweakOperations

noncomputable section

attribute [local instance] ConcreteVectorState.cstarAlgebra

section Module

variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]

/-- The source is acted on through the specified inclusion. -/
def LeftModuleMap (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) : Prop :=
  ∀ (p : P) (x : A), T (j p * x) = p * T x

/-- The analogous right module identity. -/
def RightModuleMap (j : P →⋆ₐ[ℂ] A) (T : A →L[ℂ] P) : Prop :=
  ∀ (x : A) (p : P), T (x * j p) = T x * p

theorem RightModuleMap.starConjugate_left {j : P →⋆ₐ[ℂ] A} {T : A →L[ℂ] P}
    (hT : RightModuleMap j T) : LeftModuleMap j (starConjugate T) := by
  intro p x
  simp only [starConjugate_apply, star_mul, ← map_star, hT (star x) (star p), star_star]

theorem LeftModuleMap.starConjugate_right {j : P →⋆ₐ[ℂ] A} {T : A →L[ℂ] P}
    (hT : LeftModuleMap j T) : RightModuleMap j (starConjugate T) := by
  intro x p
  simp only [starConjugate_apply, star_mul, ← map_star, hT (star p) (star x), star_star]

theorem RightModuleMap.leftAverage {j : P →⋆ₐ[ℂ] A} {T : A →L[ℂ] P} (hT : RightModuleMap j T)
    (a : RightColumn P) : RightModuleMap j (TwoSidedFloor.leftAverage j a T) := by
  intro x p
  have hh (y : A) : T (y * j p) = T y * p := hT y p
  simp only [leftAverage_apply, Finset.sum_mul, ← mul_assoc, hh]

theorem hermitianPart_bimodule {j : P →⋆ₐ[ℂ] A} {T : A →L[ℂ] P}
    (hL : LeftModuleMap j T) (hR : RightModuleMap j T) :
    LeftModuleMap j (hermitianPart T) ∧ RightModuleMap j (hermitianPart T) := by
  have hcL := hR.starConjugate_left
  have hcR := hL.starConjugate_right
  constructor
  · intro p x
    change (2 : ℂ)⁻¹ • (T (j p * x) + starConjugate T (j p * x)) =
      p * ((2 : ℂ)⁻¹ • (T x + starConjugate T x))
    rw [hL p x, hcL p x, mul_smul_comm, mul_add]
  · intro x p
    change (2 : ℂ)⁻¹ • (T (x * j p) + starConjugate T (x * j p)) =
      ((2 : ℂ)⁻¹ • (T x + starConjugate T x)) * p
    rw [hR x p, hcR x p, smul_mul_assoc, add_mul]

end Module

section WOT

variable {A P H B : Type*} [CStarAlgebra A] [CStarAlgebra P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem continuous_wot_mul_right (p : H →L[ℂ] H) :
    Continuous (fun U : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM (U.toCLM * p)) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro u v
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_id (p u) v

/-- Right modularity is closed under pointwise WOT convergence. -/
theorem rightModule_of_tendsto_wot {L : Filter B} [L.NeBot]
    (j : P →⋆ₐ[ℂ] A) (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    {f : B → A →L[ℂ] P} {T : A →L[ℂ] P} (hf : ∀ b, RightModuleMap j (f b))
    (h : ∀ x, Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (f b x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (T x))))) :
    RightModuleMap j T := by
  intro x p
  have hcomp := ((continuous_wot_mul_right (ρ p)).tendsto
    (ContinuousLinearMapWOT.ofCLM (ρ (T x)))).comp (h x)
  have he (b : B) : f b (x * j p) = f b x * p := hf b x p
  have hp : Tendsto (fun b => ContinuousLinearMapWOT.ofCLM (ρ (f b (x * j p)))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (T x * p)))) := by
    simpa only [Function.comp_def, ContinuousLinearMapWOT.toCLM_ofCLM, he, map_mul] using hcomp
  exact hρ (congrArg ContinuousLinearMapWOT.toCLM (tendsto_nhds_unique (h (x * j p)) hp))

end WOT

section Concrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "PW" => A → (H →WOT[ℂ] H)
local notation "FC" => RightColumn P

/-- A pointwise WOT limit along a single filter of normalized columns. -/
def RightLimit (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (l : Filter FC) (q R : A →L[ℂ] P) : Prop :=
  Tendsto (fun a => step (N := N) (M := M) j a (ofBoundedLinearMap M q)) l (𝓝 (ofBoundedLinearMap M R))

variable (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

variable {M N j} in
/-- Evaluate the same pointwise limit in the ambient space of weak operators. -/
theorem RightLimit.tendsto_at {l : Filter FC} {q R : A →L[ℂ] P}
    (h : RightLimit M N j l q R) (x : A) :
    Tendsto (fun a => ContinuousLinearMapWOT.ofCLM
      (M.toStarSubalgebra.subtype (rightAverage j a.entry q x))) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (M.toStarSubalgebra.subtype (R x)))) := by
  have hstep (a : FC) :
      step (N := N) (M := M) j a (ofBoundedLinearMap M q) = ofBoundedLinearMap M (rightAverage j a.entry q) :=
    rightAction_eq_rightAverage j M.toStarSubalgebra.subtype a.entry q
  have ht : Tendsto (fun a => step (N := N) (M := M) j a (ofBoundedLinearMap M q) x) l
      (𝓝 (ofBoundedLinearMap M R x)) :=
    (tendsto_pi_nhds.mp h) x
  have he (T : A →L[ℂ] P) : ofBoundedLinearMap M T x =
      ContinuousLinearMapWOT.ofCLM (M.toStarSubalgebra.subtype (T x)) := rfl
  simpa only [hstep, he] using ht

theorem rectangularBound_of_rectangularCap {q : A →L[ℂ] P} {C : ℝ}
    (h : RectangularCap N.toStarSubalgebra.subtype M.toStarSubalgebra.subtype q C) :
    RectangularBound C (ofBoundedLinearMap M q) := by
  intro m n _X
  exact h (Fin m) (Fin n) _X

theorem rectangularBound_starConjugate {q : A →L[ℂ] P} {C : ℝ}
    (h : RectangularBound C (ofBoundedLinearMap M q)) :
    RectangularBound C (ofBoundedLinearMap M (starConjugate q)) :=
  rectangularBound_of_rectangularCap M N (rectangularCap_of_concrete h).star_conjugate

/-- Quantification over every rectangularly bounded map holds at one and
the same filter; the next input map need not be known in advance. -/
def UniversalRightProperty (l : Filter FC) : Prop :=
  ∀ (q : A →L[ℂ] P) (C : ℝ), 0 ≤ C → RectangularBound C (ofBoundedLinearMap M q) →
    ∃ R : A →L[ℂ] P, RightLimit M N j l q R ∧
      RectangularBound C (ofBoundedLinearMap M R) ∧ RightModuleMap j R

/-- Both right operations, including the one on the conjugated first result,
are witnessed along the same filter on exactly normalized columns. -/
structure CommonColumnPair (l : Filter FC) (q : A →L[ℂ] P) (C : ℝ) where
  right : A →L[ℂ] P
  dualRight : A →L[ℂ] P
  rightLimit : RightLimit M N j l q right
  dualLimit : RightLimit M N j l (starConjugate right) dualRight
  rightCap : RectangularBound C (ofBoundedLinearMap M right)
  dualCap : RectangularBound C (ofBoundedLinearMap M dualRight)
  rightModule : RightModuleMap j right
  dualRightModule : RightModuleMap j dualRight

variable {M N j} in
theorem UniversalRightProperty.exists_pair {l : Filter FC}
    (h : UniversalRightProperty M N j l) {q : A →L[ℂ] P} {C : ℝ}
    (hC : 0 ≤ C) (hq : RectangularBound C (ofBoundedLinearMap M q)) :
    Nonempty (CommonColumnPair M N j l q C) := by
  obtain ⟨R, hR, hcap, hmod⟩ := h q C hC hq
  have hdual := rectangularBound_starConjugate M N hcap
  obtain ⟨S, hS, hscap, hsmod⟩ := h (starConjugate R) C hC hdual
  exact ⟨⟨R, S, hR, hS, hcap, hscap, hmod, hsmod⟩⟩

variable {M N j}
variable {l : Filter (RightColumn M.toStarSubalgebra)}
variable {q : N.toStarSubalgebra →L[ℂ] M.toStarSubalgebra}
variable {C : ℝ}

/-- The actual iterated (right then left) weak-operator average. -/
def CommonColumnPair.iterated (D : CommonColumnPair M N j l q C) : A →L[ℂ] P := starConjugate D.dualRight

/-- The Hermitian iterated map, with the same matrix floor. -/
def CommonColumnPair.output (D : CommonColumnPair M N j l q C) : A →L[ℂ] P := hermitianPart D.iterated

theorem CommonColumnPair.tendsto_left (D : CommonColumnPair M N j l q C) (x : A) :
    Tendsto (fun a => ContinuousLinearMapWOT.ofCLM
      (M.toStarSubalgebra.subtype (TwoSidedFloor.leftAverage j a D.right x))) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (M.toStarSubalgebra.subtype (D.iterated x)))) :=
  tendsto_leftAverage_of_rightAverage M.toStarSubalgebra.subtype j id D.right D.dualRight D.dualLimit.tendsto_at x

theorem CommonColumnPair.iterated_module (D : CommonColumnPair M N j l q C) [l.NeBot] :
    LeftModuleMap j D.iterated ∧ RightModuleMap j D.iterated := by
  refine ⟨D.dualRightModule.starConjugate_left, ?_⟩
  exact rightModule_of_tendsto_wot j M.toStarSubalgebra.subtype Subtype.val_injective
    (fun a => D.rightModule.leftAverage a) D.tendsto_left

theorem CommonColumnPair.output_module (D : CommonColumnPair M N j l q C) [l.NeBot] :
    LeftModuleMap j D.output ∧ RightModuleMap j D.output :=
  hermitianPart_bimodule D.iterated_module.1 D.iterated_module.2

theorem CommonColumnPair.output_star (D : CommonColumnPair M N j l q C) (x : A) : D.output (star x) = star (D.output x) :=
  hermitianPart_map_star D.iterated x

theorem CommonColumnPair.output_floor (D : CommonColumnPair M N j l q C) [l.NeBot] {δ : ℝ}
    (hC : 0 ≤ C) (hq : RectangularBound C (ofBoundedLinearMap M q))
    (hStar : ∀ x, q (star x) = star (q x)) (hFloor : MatrixFloor j M.toStarSubalgebra.subtype q δ) :
    MatrixFloor j M.toStarSubalgebra.subtype D.output δ :=
  matrixFloor_hermitianPart_of_iterated_wot_of_rectangularCap l id j N.toStarSubalgebra.subtype M.toStarSubalgebra.subtype
    Subtype.val_injective q D.right D.iterated hStar hFloor (rectangularCap_of_concrete hq)
    hC D.rightLimit.tendsto_at D.tendsto_left

theorem CommonColumnPair.output_cap (D : CommonColumnPair M N j l q C) [l.NeBot]
    (hC : 0 ≤ C) (hq : RectangularBound C (ofBoundedLinearMap M q)) :
    RectangularBound C (ofBoundedLinearMap M D.output) :=
  rectangularBound_of_rectangularCap M N ((rectangularCap_of_concrete hq).iterated_wot_hermitian
    l id j hC D.rightLimit.tendsto_at D.tendsto_left)

end Concrete

section Ultraweak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "FC" => RightColumn P

/-- Genuine continuity for the chosen concrete ultraweak topologies. -/
def IsUltraweak (T : A →L[ℂ] P) : Prop :=
  Continuous[ultraweakTopology N, ultraweakTopology M]
    (fun X : WOTCarrier N => normToWOT M (T (wotToNorm N X)))

variable {M N}

set_option maxHeartbeats 650000 in
theorem IsUltraweak.star_conjugate {T : A →L[ℂ] P} (hT : IsUltraweak M N T) :
    IsUltraweak M N (starConjugate T) := by
  let f : WOTCarrier N → WOTCarrier M := fun X => normToWOT M (T (wotToNorm N X))
  have h' : Continuous[ultraweakTopology N, ultraweakTopology M] (f ∘ starWOT N) :=
    @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology N) (ultraweakTopology M)
      _ _ hT (continuous_ultraweak_star N)
  have hc : Continuous[ultraweakTopology N, ultraweakTopology M]
      (starWOT M ∘ f ∘ starWOT N) :=
    @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M) (ultraweakTopology M)
      _ _ (continuous_ultraweak_star M) h'
  change Continuous[ultraweakTopology N, ultraweakTopology M]
    (fun X => normToWOT M (star (T (star (wotToNorm N X)))))
  exact hc

theorem IsUltraweak.hermitian_part {T : A →L[ℂ] P} (hT : IsUltraweak M N T) :
    IsUltraweak M N (hermitianPart T) :=
  continuous_ultraweak_hermitianPart N M T hT

/-- The only extra continuity step needed: for the selected filter,
normality of a rectangularly bounded input passes to its right limit.
The traceable complete-additivity result does not assert this criterion. -/
def RightNormalStability (j : P →⋆ₐ[ℂ] A) (l : Filter FC) (C : ℝ) : Prop :=
  ∀ (q R : A →L[ℂ] P), RectangularBound C (ofBoundedLinearMap M q) →
    IsUltraweak M N q → RightLimit M N j l q R → IsUltraweak M N R

theorem CommonColumnPair.output_ultraweak_of_stability
    {j : P →⋆ₐ[ℂ] A} {l : Filter FC} {q : A →L[ℂ] P} {C : ℝ}
    (D : CommonColumnPair M N j l q C) (hq : RectangularBound C (ofBoundedLinearMap M q))
    (hnormal : IsUltraweak M N q) (hStable : RightNormalStability j l C) :
    IsUltraweak M N D.output := by
  have hnR := hStable q D.right hq hnormal D.rightLimit
  have hcap := rectangularBound_starConjugate M N D.rightCap
  have hnD := hStable (starConjugate D.right) D.dualRight hcap hnR.star_conjugate D.dualLimit
  exact hnD.star_conjugate.hermitian_part

end Ultraweak

section Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "FC" => RightColumn P

open OneSidedInclusionAverage
variable (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

/-- The actual concrete inclusion supplies the one filter for the whole
construction, rather than two independently selected cluster points. -/
theorem exists_commonColumnPair (hj : IsConcreteInclusion M N j)
    (q : A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hq : RectangularBound C (ofBoundedLinearMap M q)) :
    ∃ l : Filter FC, NeBot l ∧ Nonempty (CommonColumnPair M N j l q C) := by
  obtain ⟨l, hl, h⟩ := exists_universal_rightModule_column_filter M N j hj
  have hu : UniversalRightProperty M N j l := h
  exact ⟨l, hl, hu.exists_pair hC hq⟩

/-- Full spatial matrix lower floor and rectangular cap on a Hermitian
bimodule map obtained from the concrete inclusion. No normality is asserted. -/
theorem exists_hermitian_bimodule_with_spatial_floor (hj : IsConcreteInclusion M N j)
    (q : A →L[ℂ] P) {C δ : ℝ} (hC : 0 ≤ C)
    (hq : RectangularBound C (ofBoundedLinearMap M q))
    (hStar : ∀ x, q (star x) = star (q x))
    (hFloor : MatrixFloor j M.toStarSubalgebra.subtype q δ) :
    ∃ E : A →L[ℂ] P, LeftModuleMap j E ∧ RightModuleMap j E ∧
      (∀ x, E (star x) = star (E x)) ∧ RectangularBound C (ofBoundedLinearMap M E) ∧
      MatrixFloor j M.toStarSubalgebra.subtype E δ := by
  obtain ⟨l, hl, ⟨D⟩⟩ := exists_commonColumnPair M N j hj q hC hq
  let _ : l.NeBot := hl
  refine ⟨D.output, ?_, ?_, ?_, ?_, ?_⟩
  · exact D.output_module.1
  · exact D.output_module.2
  · exact D.output_star
  · exact D.output_cap hC hq
  · exact D.output_floor hC hq hStar hFloor

open NormalAveragingLimit

/-- For either right stage, genuine normality of that stage's input
implies complete additivity of the scalar pullback at the actual limit.
In particular, its use at the second stage requires normality of the
first limit, not merely the first instance of complete additivity. -/
theorem RightLimit.hasSum_projectionFamily (hMN : M ≤ N)
    {l : Filter FC} [l.NeBot] {q R : A →L[ℂ] P} {C : ℝ}
    (hlim : RightLimit M N (StarSubalgebra.inclusion (fun _ hx => hMN hx)) l q R)
    (hC : 0 ≤ C) (hq : RectangularBound C (ofBoundedLinearMap M q))
    (hnormal : IsUltraweak M N q)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology M, inferInstance] (fun X : WOTCarrier M => ψ X.val.toCLM))
    {I : Type*} (p : I → A) (hp : ∀ i, IsStarProjection (p i).val)
    (hOrth : Pairwise (fun i k => IsStarOrtho (p i).val (p k).val)) :
    ∃ total : A, IsLUB (Set.range (finiteSum p)) total ∧
      HasSum (fun i => ψ (R (p i)).val) (ψ (R total).val) :=
  exists_hasSum_orthogonal_of_cluster hMN q R hnormal hC
    (rowAmplificationBound_of_rectangularBound M N q hq)
    (clusterOfAverages_of_right_column_tendsto M N hMN q R hq hlim) ψ hψ p hp hOrth

end Inclusion

end
end ExpectationGap.TwoSidedUniversalAverage
