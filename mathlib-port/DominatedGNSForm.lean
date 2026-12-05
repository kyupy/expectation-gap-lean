import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Domination in the concrete GNS space

If the positive functional `ψ` is dominated by `ω` on the positive cone,
the identity on representatives extends to a contraction from the GNS
space of `ω` to the GNS space of `ψ`. Its adjoint times itself represents
the dominated sesquilinear form, is a positive contraction in the
commutant, and recovers `ψ` at the canonical cyclic vector.
-/

noncomputable section
open scoped ComplexOrder InnerProductSpace

namespace Candidate2DominatedGNS

open UniformSpace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Domination is tested on nonnegative elements; no faithful state is required. -/
def DominatedBy (ψ ω : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ a : A, 0 ≤ a → ψ a ≤ ω a

variable (ψ ω : A →ₚ[ℂ] ℂ) (h : DominatedBy ψ ω)

include h in
theorem preGNS_norm_le (x : ω.PreGNS) :
    ‖ψ.toPreGNS (ω.ofPreGNS x)‖ ≤ ‖x‖ := by
  rw [ψ.preGNS_norm_def, ω.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS]
  apply Real.sqrt_le_sqrt
  exact (Complex.le_def.mp (h _ (star_mul_self_nonneg _))).1

/-- Reinterpret the same algebra representative in the dominated seminorm. -/
def preComparison : ω.PreGNS →L[ℂ] ψ.PreGNS :=
  (ψ.toPreGNS.toLinearMap.comp ω.ofPreGNS.toLinearMap).mkContinuous 1 fun x ↦ by
    change ‖ψ.toPreGNS (ω.ofPreGNS x)‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using preGNS_norm_le ψ ω h x

/-- The comparison contraction on the completed GNS spaces. -/
def comparison : ω.GNS →L[ℂ] ψ.GNS :=
  (preComparison ψ ω h).completion

@[simp]
theorem comparison_apply_coe (x : ω.PreGNS) :
    comparison ψ ω h (x : ω.GNS) = (ψ.toPreGNS (ω.ofPreGNS x) : ψ.GNS) :=
  ContinuousLinearMap.completion_apply_coe (preComparison ψ ω h) x

theorem norm_comparison_le_one : ‖comparison ψ ω h‖ ≤ 1 := by
  refine (comparison ψ ω h).opNorm_le_bound zero_le_one fun z ↦ ?_
  induction z using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih x =>
    simpa only [comparison_apply_coe, Completion.norm_coe, one_mul] using preGNS_norm_le ψ ω h x

/-- The comparison map intertwines the two left GNS representations. -/
theorem comparison_intertwines (a : A) :
    (comparison ψ ω h).comp (ω.gnsStarAlgHom a) =
      (ψ.gnsStarAlgHom a).comp (comparison ψ ω h) := by
  ext z
  induction z using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x =>
    simp [ContinuousLinearMap.comp_apply, PositiveLinearMap.gnsStarAlgHom_apply]

/-- Riesz operator for the bounded sesquilinear form on the original GNS space. -/
def density : ω.GNS →L[ℂ] ω.GNS :=
  (comparison ψ ω h).adjoint.comp (comparison ψ ω h)

theorem density_nonneg : 0 ≤ density ψ ω h :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self (comparison ψ ω h))

theorem density_le_one : density ψ ω h ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (density_nonneg ψ ω h)).mp
  rw [density, ContinuousLinearMap.norm_adjoint_comp_self]
  have hnorm := norm_comparison_le_one ψ ω h
  exact (mul_le_of_le_one_right (norm_nonneg _) hnorm).trans hnorm

theorem density_commute (a : A) : Commute (density ψ ω h) (ω.gnsStarAlgHom a) := by
  let L := comparison ψ ω h
  have hL : L.comp (ω.gnsStarAlgHom a) = (ψ.gnsStarAlgHom a).comp L :=
    comparison_intertwines ψ ω h a
  have hAdj : (ω.gnsStarAlgHom a).comp L.adjoint = L.adjoint.comp (ψ.gnsStarAlgHom a) := by
    have he := congrArg (fun W : ω.GNS →L[ℂ] ψ.GNS ↦ W.adjoint)
      (comparison_intertwines ψ ω h (star a))
    simpa only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star] using he
  change (L.adjoint.comp L).comp (ω.gnsStarAlgHom a) =
    (ω.gnsStarAlgHom a).comp (L.adjoint.comp L)
  rw [ContinuousLinearMap.comp_assoc, hL, ← ContinuousLinearMap.comp_assoc, ← hAdj,
    ContinuousLinearMap.comp_assoc]

theorem density_mem_commutant :
    density ψ ω h ∈ Set.centralizer (Set.range fun a : A ↦ ω.gnsStarAlgHom a) := by
  rw [Set.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  exact (density_commute ψ ω h a).eq.symm

/-- The bounded form on the completed space is represented by the density. -/
theorem density_inner_full (u v : ω.GNS) :
    ⟪u, density ψ ω h v⟫_ℂ = ⟪comparison ψ ω h u, comparison ψ ω h v⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (comparison ψ ω h) u (comparison ψ ω h v)

/-- The form identity in Mathlib's convention (linear in the second variable). -/
theorem density_inner (a b : A) :
    ⟪(ω.toPreGNS a : ω.GNS), density ψ ω h (ω.toPreGNS b : ω.GNS)⟫_ℂ = ψ (star a * b) := by
  rw [density, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    comparison_apply_coe, comparison_apply_coe, Completion.inner_coe]
  rfl

/-- The representing operator is uniquely determined by its dense-core coefficients. -/
theorem density_unique (T : ω.GNS →L[ℂ] ω.GNS)
    (hT : ∀ a b : A, ⟪(ω.toPreGNS a : ω.GNS), T (ω.toPreGNS b : ω.GNS)⟫_ℂ = ψ (star a * b)) :
    T = density ψ ω h := by
  ext b
  apply ext_inner_left ℂ
  intro a
  induction a, b using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a b =>
    obtain ⟨a, rfl⟩ := ω.toPreGNS.surjective a
    obtain ⟨b, rfl⟩ := ω.toPreGNS.surjective b
    exact (hT a b).trans (density_inner ψ ω h a b).symm

/-- Representing operators add when both summands and their sum are dominated by the same functional. -/
theorem density_add (φ χ : A →ₚ[ℂ] ℂ) (hφ : DominatedBy φ ω) (hχ : DominatedBy χ ω)
    (hsum : DominatedBy (φ + χ) ω) :
    density (φ + χ) ω hsum = density φ ω hφ + density χ ω hχ := by
  symm
  apply density_unique
  intro a b
  rw [add_apply, inner_add_right, density_inner, density_inner]
  rfl

/-- Canonical vector of the unital GNS representation (not normalized). -/
def cyclicVector : ω.GNS := (ω.toPreGNS 1 : ω.PreGNS)

@[simp]
theorem gns_apply_cyclicVector (a : A) :
    ω.gnsStarAlgHom a (cyclicVector ω) = (ω.toPreGNS a : ω.GNS) := by
  simp [cyclicVector, PositiveLinearMap.gnsStarAlgHom_apply]

theorem dense_cyclicVector_orbit :
    DenseRange (fun a : A ↦ ω.gnsStarAlgHom a (cyclicVector ω)) := by
  have he : Set.range (fun a : A ↦ ω.gnsStarAlgHom a (cyclicVector ω)) =
      Set.range ((↑) : ω.PreGNS → ω.GNS) := by
    simp only [gns_apply_cyclicVector]
    exact ω.toPreGNS.surjective.range_comp ((↑) : ω.PreGNS → ω.GNS)
  intro x
  rw [he]
  exact Completion.denseRange_coe x

/-- The commutant contraction recovers the dominated functional at the
canonical cyclic vector, including when the dominating functional vanishes. -/
theorem density_recovers_functional (a : A) :
    ⟪cyclicVector ω, ω.gnsStarAlgHom a (density ψ ω h (cyclicVector ω))⟫_ℂ = ψ a := by
  have hc := DFunLike.congr_fun (density_commute ψ ω h a).eq.symm (cyclicVector ω)
  change ω.gnsStarAlgHom a (density ψ ω h (cyclicVector ω)) =
    density ψ ω h (ω.gnsStarAlgHom a (cyclicVector ω)) at hc
  rw [hc, gns_apply_cyclicVector]
  simpa only [cyclicVector, star_one, one_mul] using density_inner ψ ω h 1 a

end Candidate2DominatedGNS
