import DominatedGNSForm
import PositiveFunctionalDominance

/-!
# Fixed-state transfer of a dominated positive ensemble

The comparison space is Mathlib's GNS representation of a common
dominating functional. Compressing each member of a finite ensemble
to the vector given by the density of a fixed functional preserves
positivity and bounds the sum by that fixed functional.
-/

noncomputable section
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Candidate2EnsembleTransfer

open Candidate2DominatedGNS

variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (ω : A →ₚ[ℂ] ℂ)

/-- A coefficient using an auxiliary operator and a fixed vector. -/
def form (D : ω.GNS →L[ℂ] ω.GNS) (u : ω.GNS) : A →ₗ[ℂ] ℂ where
  toFun x := ⟪u, ω.gnsStarAlgHom x (D u)⟫_ℂ
  map_add' x y := by simp [inner_add_right]
  map_smul' c x := by simp [inner_smul_right]

@[simp]
theorem form_apply (D : ω.GNS →L[ℂ] ω.GNS) (u : ω.GNS) (x : A) :
    form ω D u x = ⟪u, ω.gnsStarAlgHom x (D u)⟫_ℂ := rfl

private theorem inner_le_of_le {T U : ω.GNS →L[ℂ] ω.GNS} (h : T ≤ U) (u : ω.GNS) :
    ⟪u, T u⟫_ℂ ≤ ⟪u, U u⟫_ℂ := by
  apply sub_nonneg.mp
  simpa only [sub_apply, inner_sub_right] using
    (ContinuousLinearMap.le_def.mp h).inner_nonneg_right u

private theorem mul_le_of_commute_sub {p d e : ω.GNS →L[ℂ] ω.GNS}
    (hp : 0 ≤ p) (hde : d ≤ e) (hcomm : Commute p (e - d)) :
    p * d ≤ p * e := by
  apply sub_nonneg.mp
  simpa only [mul_sub] using Commute.mul_nonneg hp (sub_nonneg.mpr hde) hcomm

theorem form_nonneg (D : ω.GNS →L[ℂ] ω.GNS) (hD : 0 ≤ D)
    (hcomm : ∀ x : A, Commute D (ω.gnsStarAlgHom x)) (u : ω.GNS) {x : A} (hx : 0 ≤ x) :
    0 ≤ form ω D u x := by
  have hpos : 0 ≤ ω.gnsStarAlgHom x * D :=
    Commute.mul_nonneg (map_nonneg _ hx) hD (hcomm x).symm
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).inner_nonneg_right u

/-- The transferred functional for a single member of the ensemble. -/
def transferred (θ φ : A →ₚ[ℂ] ℂ) (hθ : DominatedBy θ ω) (hφ : DominatedBy φ ω) :
    A →ₚ[ℂ] ℂ where
  toLinearMap := form ω (density φ ω hφ) (density θ ω hθ (cyclicVector ω))
  monotone' := by
    intro x y hxy
    apply sub_nonneg.mp
    change 0 ≤ form ω _ _ y - form ω _ _ x
    rw [← map_sub]
    exact form_nonneg ω _ (density_nonneg φ ω hφ) (density_commute φ ω hφ) _ (sub_nonneg.mpr hxy)

@[simp]
theorem transferred_apply (θ φ : A →ₚ[ℂ] ℂ) (hθ : DominatedBy θ ω) (hφ : DominatedBy φ ω)
    (x : A) : transferred ω θ φ hθ hφ x =
      ⟪density θ ω hθ (cyclicVector ω), ω.gnsStarAlgHom x
        (density φ ω hφ (density θ ω hθ (cyclicVector ω)))⟫_ℂ := rfl

/-- Bounds the aggregate density without introducing any new operator
representation or a separate Radon–Nikodým hypothesis. -/
theorem density_sum (s : Finset I) (φ : I → A →ₚ[ℂ] ℂ) (hφ : ∀ i, DominatedBy (φ i) ω)
    (hsum : DominatedBy (∑ i ∈ s, φ i) ω) :
    (∑ i ∈ s, density (φ i) ω (hφ i)) = density (∑ i ∈ s, φ i) ω hsum := by
  apply density_unique
  intro a b
  simp only [sum_apply, inner_sum, density_inner]

/-- A positive finite ensemble with total dominated by `ω` transfers to
positive functionals whose total is dominated by the fixed `θ`. -/
theorem transferred_sum_dominated (s : Finset I) (θ : A →ₚ[ℂ] ℂ) (hθ : DominatedBy θ ω)
    (φ : I → A →ₚ[ℂ] ℂ) (hφ : ∀ i, DominatedBy (φ i) ω) (hsum : DominatedBy (∑ i ∈ s, φ i) ω) :
    DominatedBy (∑ i ∈ s, transferred ω θ (φ i) hθ (hφ i)) θ := by
  intro x hx
  let S := density θ ω hθ
  let W := density (∑ i ∈ s, φ i) ω hsum
  let Ω := cyclicVector ω
  let η := S Ω
  let p := ω.gnsStarAlgHom x
  have hp : 0 ≤ p := map_nonneg _ hx
  have hpS : Commute p S := (density_commute θ ω hθ x).symm
  have hpW : Commute p W := (density_commute (∑ i ∈ s, φ i) ω hsum x).symm
  have hs : 0 ≤ S := density_nonneg θ ω hθ
  have hss : S * S ≤ S := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hs
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hs).mpr (density_le_one θ ω hθ))
  have hW : p * W ≤ p := by
    simpa only [mul_one] using mul_le_of_commute_sub ω hp
      (density_le_one (∑ i ∈ s, φ i) ω hsum) ((Commute.one_right p).sub_right hpW)
  have hS : p * (S * S) ≤ p * S :=
    mul_le_of_commute_sub ω hp hss (hpS.sub_right (hpS.mul_right hpS))
  have hadj : S.adjoint = S := (IsSelfAdjoint.of_nonneg hs).star_eq
  calc
    _ = ⟪η, (p * W) η⟫_ℂ := by
      simp only [sum_apply, transferred_apply]
      change (∑ i ∈ s, ⟪η, p (density (φ i) ω (hφ i) η)⟫_ℂ) = ⟪η, p (W η)⟫_ℂ
      rw [← inner_sum, ← map_sum, ← sum_apply, density_sum ω s φ hφ hsum]
    _ ≤ ⟪η, p η⟫_ℂ := inner_le_of_le ω hW η
    _ = ⟪Ω, (p * (S * S)) Ω⟫_ℂ := by
      change ⟪S Ω, p (S Ω)⟫_ℂ = ⟪Ω, p (S (S Ω))⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
      exact congrArg (fun z ↦ ⟪Ω, z⟫_ℂ) (DFunLike.congr_fun hpS.eq.symm (S Ω))
    _ ≤ ⟪Ω, (p * S) Ω⟫_ℂ := inner_le_of_le ω hS Ω
    _ = θ x := density_recovers_functional θ ω hθ x

/-- The operator effect testing the refined ensemble on given elements. -/
def ensembleTest (s : Finset I) (φ : I → A →ₚ[ℂ] ℂ) (hφ : ∀ i, DominatedBy (φ i) ω)
    (r : I → A) : ω.GNS →L[ℂ] ω.GNS :=
  ∑ i ∈ s, ω.gnsStarAlgHom (r i) * density (φ i) ω (hφ i)

/-- A positive partition bounded by the unit yields an actual operator effect. -/
theorem ensembleTest_effect (s : Finset I) (φ : I → A →ₚ[ℂ] ℂ) (hφ : ∀ i, DominatedBy (φ i) ω)
    (r : I → A) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr : ∑ i ∈ s, r i ≤ 1) :
    0 ≤ ensembleTest ω s φ hφ r ∧ ensembleTest ω s φ hφ r ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i hi ↦ Commute.mul_nonneg (map_nonneg _ (hr0 i hi))
      (density_nonneg (φ i) ω (hφ i)) (density_commute (φ i) ω (hφ i) (r i)).symm
  · calc
      _ ≤ ∑ i ∈ s, ω.gnsStarAlgHom (r i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hp : 0 ≤ ω.gnsStarAlgHom (r i) := map_nonneg _ (hr0 i hi)
        have hcomm := (density_commute (φ i) ω (hφ i) (r i)).symm
        simpa only [mul_one] using mul_le_of_commute_sub ω hp (density_le_one (φ i) ω (hφ i))
          ((Commute.one_right _).sub_right hcomm)
      _ = ω.gnsStarAlgHom (∑ i ∈ s, r i) := by rw [map_sum]
      _ ≤ 1 := by simpa only [map_one] using OrderHomClass.mono ω.gnsStarAlgHom hr

/-- An actual coefficient of the test operator is the corresponding
sum of coefficients, for any choice of vector. -/
theorem ensembleTest_inner (s : Finset I) (φ : I → A →ₚ[ℂ] ℂ) (hφ : ∀ i, DominatedBy (φ i) ω)
    (r : I → A) (u : ω.GNS) :
    ⟪u, ensembleTest ω s φ hφ r u⟫_ℂ =
      ∑ i ∈ s, ⟪u, ω.gnsStarAlgHom (r i) (density (φ i) ω (hφ i) u)⟫_ℂ := by
  simp only [ensembleTest, sum_apply, inner_sum, mul_apply_eq_comp]

/-- The aggregate error is bounded by the fixed-state mass loss. The
hypothesis that the aggregate test is an effect is explicit. -/
theorem transferred_aggregate_error (s : Finset I) (θ : A →ₚ[ℂ] ℂ) (hθ : DominatedBy θ ω)
    (φ : I → A →ₚ[ℂ] ℂ) (hφ : ∀ i, DominatedBy (φ i) ω) (r : I → A)
    (hK0 : 0 ≤ ensembleTest ω s φ hφ r) (hK1 : ensembleTest ω s φ hφ r ≤ 1)
    {M κ : ℝ} (hM : (ω 1).re ≤ M) (hκ : (ω 1).re - (θ 1).re ≤ κ) :
    ‖(∑ i ∈ s, transferred ω θ (φ i) hθ (hφ i) (r i)) - ∑ i ∈ s, φ i (r i)‖ ≤
      2 * Real.sqrt (M * κ) := by
  let S := density θ ω hθ
  let Ω := cyclicVector ω
  let K := ensembleTest ω s φ hφ r
  have hnorm : ‖Ω‖ ^ 2 = (ω 1).re := by
    change ‖(ω.toPreGNS 1 : ω.GNS)‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe]
    have hn := congrArg Complex.re (ω.preGNS_norm_sq (ω.toPreGNS 1))
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re, PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul] using hn
  have hretained : ⟪Ω, S Ω⟫_ℂ = θ 1 := by
    simpa only [map_one, one_apply_eq_self] using density_recovers_functional θ ω hθ 1
  have hbound := Candidate2Dominance.fixed_state_mass_error K S hK0 hK1
    (density_nonneg θ ω hθ) (density_le_one θ ω hθ) Ω (M := M) (κ := κ) (hnorm.trans_le hM)
    (by rw [← inner_conj_symm, Complex.conj_re, hretained, hnorm]; exact hκ)
  rw [← Complex.norm_conj, map_sub, inner_conj_symm, inner_conj_symm] at hbound
  rw [ensembleTest_inner, ensembleTest_inner] at hbound
  simpa only [transferred_apply, density_recovers_functional, Ω, S] using hbound

end Candidate2EnsembleTransfer
