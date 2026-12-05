import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Displacement in a Hilbert-space orbit

An isometric action preserves the unique point of smallest norm in the
norm-closed convex hull of an orbit. With no nonzero invariant vector,
that point is zero. A closed real half-space then gives the displacement
bound. No amenability or local compactness of the action is needed.
-/

noncomputable section

open scoped InnerProductSpace

namespace Candidate2Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Existence and uniqueness of a minimum-norm point in a nonempty
closed convex subset of a Hilbert space. -/
theorem existsUnique_minimum_norm [CompleteSpace H] {K : Set H} (hK : K.Nonempty)
    (hc : Convex ℝ K) (hclosed : IsClosed K) :
    ∃! y, y ∈ K ∧ ∀ z ∈ K, ‖y‖ ≤ ‖z‖ := by
  let := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨y, hy, hyinf⟩ := exists_norm_eq_iInf_of_complete_convex hK hclosed.isComplete hc (0 : H)
  simp only [zero_sub, norm_neg] at hyinf
  have hbd : BddBelow (Set.range fun z : K => ‖(z : H)‖) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
  have hymin (z : H) (hz : z ∈ K) : ‖y‖ ≤ ‖z‖ := hyinf.trans_le (ciInf_le hbd ⟨z, hz⟩)
  refine ⟨y, ⟨hy, hymin⟩, ?_⟩
  rintro z ⟨hz, hzmin⟩
  have hnorm : ‖z‖ = ‖y‖ := le_antisymm (hzmin y hy) (hymin z hz)
  have hmid : (1 / 2 : ℝ) • (z + y) ∈ K := by
    rw [smul_add]
    exact (convex_iff_add_mem.1 hc) hz hy (by norm_num) (by norm_num) (by norm_num)
  have hq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hymin _ hmid)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hq
  have hp := parallelogram_law_with_norm_mul ℝ z y
  rw [hnorm] at hp
  have hn : ‖z - y‖ ^ 2 = 0 := by
    nlinarith only [hq, hp, sq_nonneg ‖z - y‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

section Action

variable {G : Type*} [Monoid G]

/-- Orbit of a vector under a complex-linear isometric representation. -/
def orbit (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) : Set H :=
  Set.range fun g => ρ g x

theorem orbit_nonempty (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) : (orbit ρ x).Nonempty :=
  ⟨ρ 1 x, 1, rfl⟩

theorem orbit_mapsTo (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (x : H) :
    Set.MapsTo (ρ g) (orbit ρ x) (orbit ρ x) := by
  rintro _ ⟨h, rfl⟩
  refine ⟨g * h, ?_⟩
  change ρ (g * h) x = ρ g (ρ h x)
  rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

theorem closedConvexHull_orbit_mapsTo (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (x : H) :
    Set.MapsTo (ρ g) (closedConvexHull ℝ (orbit ρ x)) (closedConvexHull ℝ (orbit ρ x)) := by
  let f := (ρ g).toLinearIsometry.toContinuousLinearMap
  have hs : orbit ρ x ⊆ f ⁻¹' closedConvexHull ℝ (orbit ρ x) := by
    intro y hy
    exact subset_closedConvexHull (orbit_mapsTo ρ g x hy)
  exact closedConvexHull_min hs
    (convex_closedConvexHull.linear_preimage (f.restrictScalars ℝ).toLinearMap)
    (isClosed_closedConvexHull.preimage f.continuous)

/-- A minimum-norm point in the closed convex hull of an orbit is fixed
by every operator of the action. -/
theorem exists_fixed_minimum_norm [CompleteSpace H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) :
    ∃ y ∈ closedConvexHull ℝ (orbit ρ x),
      (∀ g : G, ρ g y = y) ∧ ∀ z ∈ closedConvexHull ℝ (orbit ρ x), ‖y‖ ≤ ‖z‖ := by
  obtain ⟨y, hy, huniq⟩ := existsUnique_minimum_norm
    ((orbit_nonempty ρ x).mono subset_closedConvexHull)
    convex_closedConvexHull isClosed_closedConvexHull
  refine ⟨y, hy.1, ?_, hy.2⟩
  intro g
  refine huniq _ ⟨closedConvexHull_orbit_mapsTo ρ g x hy.1, ?_⟩
  intro z hz
  rw [LinearIsometryEquiv.norm_map]
  exact hy.2 z hz

theorem zero_mem_closedConvexHull_orbit [CompleteSpace H] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (hfixed : ∀ y : H, (∀ g : G, ρ g y = y) → y = 0) (x : H) :
    0 ∈ closedConvexHull ℝ (orbit ρ x) := by
  obtain ⟨y, hy, hfy, -⟩ := exists_fixed_minimum_norm ρ x
  simpa only [hfixed y hfy] using hy

/-- A strict displacement bound from membership of zero in the closed
convex hull. If every displacement is smaller, the orbit lies in the half-space
`re ⟪x, y⟫ ≥ (1 - c²/2) ‖x‖²`, which excludes zero. -/
theorem exists_displacement_gt_of_zero_mem (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    {x : H} (hx : x ≠ 0) (horbit : 0 ∈ closedConvexHull ℝ (orbit ρ x))
    {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ^ 2 < 2) :
    ∃ g : G, c * ‖x‖ < ‖ρ g x - x‖ := by
  let := InnerProductSpace.rclikeToReal ℂ H
  let F := innerSL ℝ x
  let b : ℝ := (1 - c ^ 2 / 2) * ‖x‖ ^ 2
  have hb : 0 < b := mul_pos (by linarith only [hc]) (pow_pos (norm_pos_iff.2 hx) _)
  by_contra! h
  have hs : orbit ρ x ⊆ F ⁻¹' Set.Ici b := by
    rintro _ ⟨g, rfl⟩
    change b ≤ ⟪x, ρ g x⟫_ℝ
    obtain hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₀ (norm_nonneg _))).2 (h g)
    rw [norm_sub_rev, mul_pow] at hsq
    have hinner := norm_sub_sq_real x (ρ g x)
    rw [LinearIsometryEquiv.norm_map] at hinner
    dsimp only [b]
    nlinarith only [hinner, hsq]
  have hz := closedConvexHull_min hs ((convex_Ici b).linear_preimage F.toLinearMap)
    (isClosed_Ici.preimage F.continuous) horbit
  change b ≤ F 0 at hz
  rw [map_zero] at hz
  exact (not_le_of_gt hb) hz

/-- Every nonzero vector moves by a factor strictly larger than any
fixed nonnegative constant below `√2`. -/
theorem exists_displacement_gt_of_no_fixed [CompleteSpace H] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (hfixed : ∀ y : H, (∀ g : G, ρ g y = y) → y = 0)
    {x : H} (hx : x ≠ 0) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < Real.sqrt 2) :
    ∃ g : G, c * ‖x‖ < ‖ρ g x - x‖ := by
  apply exists_displacement_gt_of_zero_mem ρ hx (zero_mem_closedConvexHull_orbit ρ hfixed x) hc₀
  simpa only [Real.sq_sqrt zero_le_two] using
    (sq_lt_sq₀ hc₀ (Real.sqrt_nonneg _)).2 hc

theorem exists_displacement_gt_five_quarters [CompleteSpace H] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (hfixed : ∀ y : H, (∀ g : G, ρ g y = y) → y = 0) {x : H} (hx : x ≠ 0) :
    ∃ g : G, (5 / 4 : ℝ) * ‖x‖ < ‖ρ g x - x‖ :=
  exists_displacement_gt_of_zero_mem ρ hx (zero_mem_closedConvexHull_orbit ρ hfixed x)
    (by norm_num) (by norm_num)

end Action

section Unitaries

variable [CompleteSpace H]

/-- For commuting unitary left and right operators, the displacement
under their quotient is the corresponding left/right difference. -/
theorem norm_unitary_quotient_displacement {L R : unitary (H →L[ℂ] H)}
    (h : Commute (L : H →L[ℂ] H) (R : H →L[ℂ] H)) (x : H) :
    ‖((L : H →L[ℂ] H) * star (R : H →L[ℂ] H)) x - x‖ =
      ‖(L : H →L[ℂ] H) x - (R : H →L[ℂ] H) x‖ := by
  have he : (R : H →L[ℂ] H) * ((L : H →L[ℂ] H) * star (R : H →L[ℂ] H)) =
      (L : H →L[ℂ] H) := by
    rw [← mul_assoc, ← h.eq, mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]
  calc
    _ = ‖(R : H →L[ℂ] H) (((L : H →L[ℂ] H) * star (R : H →L[ℂ] H)) x - x)‖ :=
      (Unitary.norm_map R _).symm
    _ = _ := by
      rw [map_sub]
      have hx := congrArg (fun f : H →L[ℂ] H => f x) he
      exact congrArg (fun z : H => ‖z - (R : H →L[ℂ] H) x‖) hx

variable {G : Type*} [Monoid G]

/-- Unitary-operator version suitable for the left/right action of a correspondence. -/
theorem exists_unitary_displacement_gt_five_quarters (ρ : G →* unitary (H →L[ℂ] H))
    (hfixed : ∀ y : H, (∀ g : G, (ρ g : H →L[ℂ] H) y = y) → y = 0)
    {x : H} (hx : x ≠ 0) :
    ∃ g : G, (5 / 4 : ℝ) * ‖x‖ < ‖(ρ g : H →L[ℂ] H) x - x‖ :=
  exists_displacement_gt_five_quarters (Unitary.linearIsometryEquiv.toMonoidHom.comp ρ) hfixed hx

/-- Specialization to a representation written as a quotient of commuting
left and right unitary actions. It obtains a large left/right commutator
without importing any particular algebraic construction of the action. -/
theorem exists_left_right_displacement_gt_five_quarters
    (ρ : G →* unitary (H →L[ℂ] H)) (L R : G → unitary (H →L[ℂ] H))
    (hρ : ∀ g, (ρ g : H →L[ℂ] H) = (L g : H →L[ℂ] H) * star (R g : H →L[ℂ] H))
    (hcomm : ∀ g, Commute (L g : H →L[ℂ] H) (R g : H →L[ℂ] H))
    (hfixed : ∀ y : H, (∀ g : G, (ρ g : H →L[ℂ] H) y = y) → y = 0)
    {x : H} (hx : x ≠ 0) :
    ∃ g : G, (5 / 4 : ℝ) * ‖x‖ < ‖(L g : H →L[ℂ] H) x - (R g : H →L[ℂ] H) x‖ := by
  obtain ⟨g, hg⟩ := exists_unitary_displacement_gt_five_quarters ρ hfixed hx
  rw [hρ g, norm_unitary_quotient_displacement (hcomm g) x] at hg
  exact ⟨g, hg⟩

end Unitaries

end Candidate2Orbit
