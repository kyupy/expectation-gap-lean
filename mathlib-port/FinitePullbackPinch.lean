import ConcreteCornerAlgebra
import DominatedGNSForm
import NormalJordanCompression
import NormalizeNormalExpectation
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Pulling the finite scalar score back to a corner correspondence

A functional dominated by a fixed positive `θ` vanishes off a projection
`s` whenever `θ (1 - s) = 0`. Its restriction to the concrete corner
therefore recovers both the original test value and its unit mass. The
domination density on that corner is an actual commutant effect in
Mathlib's GNS representation.

The two analytic interfaces kept explicit are the one-effect modular
inequality in that GNS representation and the diagonal coefficient
identity of the spatially induced correspondence.
-/

noncomputable section
open MulOpposite
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Candidate2FinitePullback

open Candidate2AlgebraCorner Candidate2DominatedGNS Candidate2Refinement
open ExpectationGap.ConcreteVectorState

local notation "𝓑(" K ")" => (K →L[ℂ] K)

section SupportCorner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- Restriction of a positive functional along the concrete corner
embedding, with the corner's own unit. -/
def restrictCorner (M : VonNeumannAlgebra H) (s : M.toStarSubalgebra) (hs : IsStarProjection s)
    (φ : M.toStarSubalgebra →ₚ[ℂ] ℂ) : (corner M s hs).toStarSubalgebra →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (φ.toLinearMap.comp (LinearMap.ofClass (embedding M s hs)))
    (fun _ ha ↦ φ.map_nonneg (map_nonneg (embedding M s hs) ha))

@[simp]
theorem restrictCorner_apply (M : VonNeumannAlgebra H) (s : M.toStarSubalgebra) (hs : IsStarProjection s)
    (φ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (a : (corner M s hs).toStarSubalgebra) :
    restrictCorner M s hs φ a = φ (embedding M s hs a) := rfl

/-- Domination survives restriction to the concrete corner. -/
theorem restrictCorner_dominated (M : VonNeumannAlgebra H) (s : M.toStarSubalgebra)
    (hs : IsStarProjection s) (φ θ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hφ : DominatedBy φ θ) :
    DominatedBy (restrictCorner M s hs φ) (restrictCorner M s hs θ) :=
  fun _ ha ↦ hφ _ (map_nonneg (embedding M s hs) ha)

/-- A dominated functional is recovered by compression to the supporting
projection, and its restriction has exactly the same mass. -/
theorem restrictCorner_recovers (M : VonNeumannAlgebra H) (s : M.toStarSubalgebra)
    (hs : IsStarProjection s) (φ θ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hθ : θ (1 - s) = 0)
    (hφ : DominatedBy φ θ) :
    (∀ a : M.toStarSubalgebra, restrictCorner M s hs φ (compression M s hs a) = φ a) ∧
    restrictCorner M s hs φ 1 = φ 1 := by
  have hn : 0 ≤ 1 - s := hs.one_sub_nonneg
  have hzero : φ (1 - s) = 0 := le_antisymm ((hφ _ hn).trans_eq hθ) (φ.map_nonneg hn)
  obtain ⟨hL, hR⟩ := ExpectationGapCompression.null_effect_mul φ hn (sub_le_self _ hs.nonneg) hzero
  have hLs (a : M.toStarSubalgebra) : φ (s * a) = φ a := by
    have h := hL a
    rw [sub_mul, one_mul, map_sub, sub_eq_zero] at h
    exact h.symm
  have hRs (a : M.toStarSubalgebra) : φ (a * s) = φ a := by
    have h := hR a
    rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h
    exact h.symm
  constructor
  · intro a
    rw [restrictCorner_apply, embedding_compression, hRs, hLs]
  · rw [restrictCorner_apply, embedding_unit]
    simpa only [mul_one] using hLs 1

/-- The concrete compression of a selfadjoint ambient element is selfadjoint. -/
theorem compression_selfadjoint (M : VonNeumannAlgebra H) (s : M.toStarSubalgebra)
    (hs : IsStarProjection s) {a : M.toStarSubalgebra} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (compression M s hs a) := by
  rw [isSelfAdjoint_iff]
  apply embedding_injective M s hs
  simp only [map_star, embedding_compression, star_mul, hs.isSelfAdjoint.star_eq, ha.star_eq, mul_assoc]

end SupportCorner

section GNSBound

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The diagonal of the pairing in the support-corner representation. -/
def modularDiagonal (ω : A →ₚ[ℂ] ℂ) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(ω.GNS)) (a : A) : ℝ :=
  (⟪ω.gnsStarAlgHom a (cyclicVector ω), R (op a) (cyclicVector ω)⟫_ℂ).re

/-- The precise scalar input provided by the Tomita one-effect estimate
for the cyclic separating representation of the support corner. -/
def HasModularEffectBound (ω : A →ₚ[ℂ] ℂ) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(ω.GNS)) : Prop :=
  ∀ (a : A) (B : 𝓑(ω.GNS)), IsSelfAdjoint a → 0 ≤ B → B ≤ 1 →
    (∀ x : A, Commute B (ω.gnsStarAlgHom x)) →
    (⟪ω.gnsStarAlgHom a (cyclicVector ω), B (cyclicVector ω)⟫_ℂ).re ^ 2 ≤
      modularDiagonal ω R a * (⟪cyclicVector ω, B (cyclicVector ω)⟫_ℂ).re

/-- The actual dominated GNS operator plugs into the one-effect estimate:
there is no choice of density or vector for the dominated functional. -/
theorem dominated_modular_score_bound (ω φ : A →ₚ[ℂ] ℂ) (hφ : DominatedBy φ ω)
    (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(ω.GNS)) (hR : HasModularEffectBound ω R)
    {a : A} (ha : IsSelfAdjoint a) :
    (φ a).re ^ 2 ≤ modularDiagonal ω R a * (φ 1).re := by
  let B := density φ ω hφ
  let Ω := cyclicVector ω
  have hcoef : ⟪ω.gnsStarAlgHom a Ω, B Ω⟫_ℂ = φ a := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ha.star_eq]
    exact density_recovers_functional φ ω hφ a
  have hmass : ⟪Ω, B Ω⟫_ℂ = φ 1 := by
    simpa only [map_one, one_apply_eq_self] using density_recovers_functional φ ω hφ 1
  have h := hR a B ha (density_nonneg φ ω hφ) (density_le_one φ ω hφ) (density_commute φ ω hφ)
  change (⟪ω.gnsStarAlgHom a Ω, B Ω⟫_ℂ).re ^ 2 ≤ _ * (⟪Ω, B Ω⟫_ℂ).re at h
  rwa [hcoef, hmass] at h

end GNSBound

section Pullback

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

set_option maxHeartbeats 900000 in
/-- Pull the genuine scalar estimate back to an ambient projection score.
The left/right block identity is the spatial induction interface. -/
theorem pullback_projection_score
    {P : Type*} [CStarAlgebra P] (M : VonNeumannAlgebra H)
    (j : P →⋆ₐ[ℂ] M.toStarSubalgebra)
    (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (ξ : K)
    (s : M.toStarSubalgebra) (hs : IsStarProjection s)
    (θ φ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (hθ : θ (1 - s) = 0) (hφ : DominatedBy φ θ)
    (R₀ : (corner M s hs).toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑((restrictCorner M s hs θ).GNS))
    (hR₀ : HasModularEffectBound (restrictCorner M s hs θ) R₀)
    (p : P) (hp : IsStarProjection p)
    (hdiag : modularDiagonal (restrictCorner M s hs θ) R₀ (compression M s hs (j p)) =
      ‖block L R p ξ‖ ^ 2) :
    (φ (j p)).re ^ 2 ≤ ‖block L R p ξ‖ ^ 2 * (φ 1).re := by
  let C := (corner M s hs).toStarSubalgebra
  let a : C := compression M s hs (j p)
  let ω : C →ₚ[ℂ] ℂ := restrictCorner M s hs θ
  let ψ : C →ₚ[ℂ] ℂ := restrictCorner M s hs φ
  have ha₀ : IsSelfAdjoint (j p) := hp.isSelfAdjoint.map j
  have ha : IsSelfAdjoint a := compression_selfadjoint M s hs ha₀
  have hd : DominatedBy ψ ω := restrictCorner_dominated M s hs φ θ hφ
  have h : (ψ a).re ^ 2 ≤ modularDiagonal ω R₀ a * (ψ 1).re :=
    dominated_modular_score_bound ω ψ hd R₀ hR₀ ha
  obtain ⟨hvalue, hmass⟩ := restrictCorner_recovers M s hs φ θ hθ hφ
  have hv : ψ a = φ (j p) := hvalue (j p)
  have hm : ψ 1 = φ 1 := hmass
  have hq : modularDiagonal ω R₀ a = ‖block L R p ξ‖ ^ 2 := hdiag
  rwa [hv, hm, hq] at h

end Pullback

section FiniteSum

variable {A P K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra P] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [StarOrderedRing A] in
/-- If a positive finite sum is dominated, each cell is dominated. -/
theorem cell_dominated {I : Type*} [Fintype I] (b : I → A →ₚ[ℂ] ℂ) (θ : A →ₚ[ℂ] ℂ)
    (h : DominatedBy (∑ i, b i) θ) (i : I) : DominatedBy (b i) θ := by
  intro a ha
  have hsum : (∑ k, b k a) ≤ θ a := by simpa only [sum_apply] using h a ha
  exact (Finset.single_le_sum (fun k _ ↦ (b k).map_nonneg ha) (Finset.mem_univ i)).trans hsum

/-- Scalar finite Cauchy–Schwarz converts all the pointwise squared
bounds into the product of total mass and the norm of the pinch. -/
theorem sum_score_le_pinch_mul_sqrt
    (j : P →⋆ₐ[ℂ] A) (L : P →⋆ₐ[ℂ] 𝓑(K)) (R : Pᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (C : Partition P) (ξ : K)
    (b : C.I → A →ₚ[ℂ] ℂ) (θ : A →ₚ[ℂ] ℂ) (hdom : DominatedBy (∑ i, b i) θ)
    (hcell : ∀ i, (b i (j (C.e i))).re ^ 2 ≤ ‖block L R (C.e i) ξ‖ ^ 2 * (b i 1).re) :
    (∑ i, b i (j (C.e i))).re ≤ ‖C.diagonal L R ξ‖ * Real.sqrt (θ 1).re := by
  let f := fun i : C.I ↦ ‖block L R (C.e i) ξ‖ ^ 2
  let g := fun i : C.I ↦ (b i 1).re
  have hf (i : C.I) : 0 ≤ f i := sq_nonneg _
  have hg (i : C.I) : 0 ≤ g i := (Complex.le_def.mp ((b i).map_nonneg zero_le_one)).1
  have hs : (∑ i, g i) ≤ (θ 1).re := by
    have h := (Complex.le_def.mp (hdom 1 zero_le_one)).1
    have hsum : ((∑ i, b i) 1).re = ∑ i, g i := by
      rw [sum_apply]
      exact map_sum Complex.reAddGroupHom (fun i ↦ b i 1) Finset.univ
    rwa [hsum] at h
  have hy (i : C.I) : (b i (j (C.e i))).re ≤ Real.sqrt (f i) * Real.sqrt (g i) := by
    have h0 : 0 ≤ (b i (j (C.e i))).re :=
      (Complex.le_def.mp ((b i).map_nonneg ((C.projection i).map j).nonneg)).1
    apply (sq_le_sq₀ h0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (hf i), Real.sq_sqrt (hg i)]
    exact hcell i
  calc
    _ = ∑ i, (b i (j (C.e i))).re := map_sum Complex.reAddGroupHom _ Finset.univ
    _ ≤ ∑ i, Real.sqrt (f i) * Real.sqrt (g i) := Finset.sum_le_sum fun i _ ↦ hy i
    _ ≤ Real.sqrt (∑ i, f i) * Real.sqrt (∑ i, g i) := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
    _ = ‖C.diagonal L R ξ‖ * Real.sqrt (∑ i, g i) := by
      change Real.sqrt (∑ i, ‖block L R (C.e i) ξ‖ ^ 2) * _ = _
      rw [← C.energy_eq_sum L R hcomm, Cut.energy, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (norm_nonneg _)

end FiniteSum

section CentralConclusion

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- A unitary-central vector is central for all elements of the actual
corner, because its unitary elements span it over the complex numbers. -/
theorem central_of_corner_unitaries (P : VonNeumannAlgebra H)
    (L : P.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    {p : P.toStarSubalgebra} (hp : IsStarProjection p) (z : K)
    (hu : ∀ u : unitary (corner P p hp).toStarSubalgebra,
      L (embedding P p hp u) z = R (op (embedding P p hp u)) z) :
    ∀ a : P.toStarSubalgebra, p * a * p = a → L a z = R (op a) z := by
  let D : (corner P p hp).toStarSubalgebra →ₗ[ℂ] K :=
    ((ContinuousLinearMap.apply ℂ K z).toLinearMap.comp
      (Candidate2ConcretePinch.actionDifference L R)).comp (LinearMap.ofClass (embedding P p hp))
  have hD (x : (corner P p hp).toStarSubalgebra) :
      D x = L (embedding P p hp x) z - R (op (embedding P p hp x)) z := rfl
  have hk (a : (corner P p hp).toStarSubalgebra) : a ∈ unitary _ → a ∈ D.ker := by
    intro ha
    apply LinearMap.mem_ker.mpr
    rw [hD]
    exact sub_eq_zero.mpr (hu ⟨a, ha⟩)
  have hspan : Submodule.span ℂ (unitary (corner P p hp).toStarSubalgebra :
      Set (corner P p hp).toStarSubalgebra) ≤ D.ker := Submodule.span_le.mpr hk
  rw [CStarAlgebra.span_unitary] at hspan
  intro a ha
  let x := compression P p hp a
  have he : embedding P p hp x = a := (embedding_compression P p hp a).trans ha
  have hd : D x = 0 := LinearMap.mem_ker.mp (hspan (Submodule.mem_top : x ∈ ⊤))
  rw [hD, he] at hd
  exact sub_eq_zero.mp hd

/-- A positive uniform pinch norm floor forces a nonzero central vector
for some geometric corner of some refinement of the fixed partition. -/
theorem exists_central_corner_of_pinch_floor (P : VonNeumannAlgebra H)
    (L : P.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (B : Partition P.toStarSubalgebra) (ξ : K)
    {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ F : Partition P.toStarSubalgebra, Refines F B → δ ≤ ‖F.diagonal L R ξ‖) :
    ∃ F : Partition P.toStarSubalgebra, Refines F B ∧ ∃ i : F.I, ∃ z : K,
      z ≠ 0 ∧ L (F.e i) z = z ∧ R (op (F.e i)) z = z ∧
      ∀ a : P.toStarSubalgebra, F.e i * a * F.e i = a → L a z = R (op a) z := by
  classical
  by_contra h
  have hfixed (F : Partition P.toStarSubalgebra) (hF : Refines F B) (i : F.I) :
      NoCornerFixed P L R (F.e i) (F.projection i) := by
    intro z hl hr hu
    by_contra hne
    exact h ⟨F, hF, i, z, hne, hl, hr,
      central_of_corner_unitaries P L R (F.projection i) z hu⟩
  exact (not_uniform_positive_floor_of_noCornerFixed P L R hcomm B ξ hδ hfixed) hfloor

end CentralConclusion

section Assembly

variable {H J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

set_option maxHeartbeats 900000 in
/-- Feed the retained-score interface of FiniteTesterEnsemble into
the fixed support-corner model. The same vector and the same correspondence
are used for every refinement, so a nonzero corner-central vector follows. -/
theorem exists_central_corner_of_fixed_score
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra J)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (L : P.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K)) (R : P.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) (ξ : K)
    (s : N.toStarSubalgebra) (hs : IsStarProjection s)
    (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (hθ : θ (1 - s) = 0)
    (R₀ : (corner N s hs).toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑((restrictCorner N s hs θ).GNS))
    (hR₀ : HasModularEffectBound (restrictCorner N s hs θ) R₀)
    (hdiag : ∀ p : P.toStarSubalgebra, IsStarProjection p →
      modularDiagonal (restrictCorner N s hs θ) R₀ (compression N s hs (j p)) =
        ‖block L R p ξ‖ ^ 2)
    (B : Partition P.toStarSubalgebra) {c : ℝ} (hc : 0 < c)
    (hscore : ∀ F : Partition P.toStarSubalgebra, Refines F B →
      ∃ b : F.I → N.toStarSubalgebra →ₚ[ℂ] ℂ, DominatedBy (∑ i, b i) θ ∧
        c ≤ (∑ i, b i (j (F.e i))).re) :
    ∃ F : Partition P.toStarSubalgebra, Refines F B ∧ ∃ i : F.I, ∃ z : K,
      z ≠ 0 ∧ L (F.e i) z = z ∧ R (op (F.e i)) z = z ∧
      ∀ a : P.toStarSubalgebra, F.e i * a * F.e i = a → L a z = R (op a) z := by
  have hm : 0 ≤ (θ 1).re := (Complex.le_def.mp (θ.map_nonneg zero_le_one)).1
  have hd : 0 < Real.sqrt ((θ 1).re + 1) := Real.sqrt_pos.2 (by linarith)
  apply exists_central_corner_of_pinch_floor P L R hcomm B ξ
    (div_pos hc hd : 0 < c / Real.sqrt ((θ 1).re + 1))
  intro F hF
  obtain ⟨b, hb, hsc⟩ := hscore F hF
  have hpoint (i : F.I) : (b i (j (F.e i))).re ^ 2 ≤ ‖block L R (F.e i) ξ‖ ^ 2 * (b i 1).re :=
    pullback_projection_score N j L R ξ s hs θ (b i) hθ (cell_dominated b θ hb i)
      R₀ hR₀ (F.e i) (F.projection i) (hdiag (F.e i) (F.projection i))
  have hsum := sum_score_le_pinch_mul_sqrt j L R hcomm F ξ b θ hb hpoint
  exact (div_le_iff₀ hd).2 (hsc.trans (hsum.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))))

end Assembly

end Candidate2FinitePullback
