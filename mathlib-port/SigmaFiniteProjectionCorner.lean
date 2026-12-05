import ConcreteFiniteVectorSupport
import ConcreteCornerAlgebra
import NormalizeNormalExpectation

/-! A nonzero represented projection has a nonzero subprojection whose
concrete corner admits a faithful normal state. This does not turn the
state into a trace; that additional statement for finite projections
is logically separate. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical ComplexOrder Topology InnerProductSpace

namespace ExpectationGap.SigmaFiniteProjectionCorner

open ConcreteFiniteVectorSupport ConcreteVectorState Candidate2AlgebraCorner
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 65000

/-- The faithful normal state formulation of σ-finiteness, on the
actual ultraweak topology. -/
def HasFaithfulNormalState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∃ φ : M.toStarSubalgebra →P[ℂ] ℂ, φ 1 = 1 ∧
    Continuous[ultraweakTopology M, inferInstance] (fun X : WOTCarrier M => φ (wotToNorm M X)) ∧
    ∀ a : M.toStarSubalgebra, 0 ≤ a → φ a = 0 → a = 0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem singleton_below (M : VonNeumannAlgebra H) (p : M.toStarSubalgebra)
    (hp : IsStarProjection p) {ξ : H} (hξ : p.val ξ = ξ) :
    p * support M {ξ} = support M {ξ} := by
  have hp' : IsStarProjection p.val := hp.map M.toStarSubalgebra.subtype
  have he : supportSpace M {ξ} ≤ p.val.range := by
    apply Submodule.topologicalClosure_minimal _ _ hp'.isIdempotentElem.isClosed_range
    apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, η, hη, rfl⟩
    rw [Finset.mem_singleton.mp hη]
    refine ⟨b ξ, ?_⟩
    have hc := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb p.val p.property) ξ
    change p.val (b ξ) = b (p.val ξ) at hc
    rw [hξ] at hc
    exact hc
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have hx : (support M {ξ}).val x ∈ p.val.range := he (support_range M {ξ} ▸ ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := hx
  change p.val ((support M {ξ}).val x) = (support M {ξ}).val x
  rw [← hy]
  exact DFunLike.congr_fun hp'.isIdempotentElem.eq y

/-- A singleton support is nonzero for a unit vector and has a
faithful normal state on its genuine represented corner. -/
theorem hasFaithfulNormalState_singleton (M : VonNeumannAlgebra H) {ξ : H} (hξ : ‖ξ‖ = 1)
    (hq : IsStarProjection (support M {ξ})) :
    HasFaithfulNormalState (corner M (support M {ξ}) hq) := by
  classical
  let q := support M {ξ}
  let D := definingProjection M q hq
  let C := corner M q hq
  let η := toRange D ξ
  have hqξ : q.val ξ = ξ := support_apply_of_mem M (Finset.mem_singleton_self ξ)
  have hi : includeRange D η = ξ := hqξ
  have hη : ‖η‖ = 1 := (D.inclusion.norm_map η).symm.trans (by change ‖includeRange D η‖ = 1; rw [hi, hξ])
  let φ := positiveVectorFunctional C η
  have hn : φ 1 = 1 := vectorFunctional_one C hη
  refine ⟨φ, hn, continuous_vectorFunctional_ultraweak C η, ?_⟩
  intro a hapos hφ
  by_contra hane
  let r : ℝ := ‖a‖⁻¹
  let b : C.toStarSubalgebra := (r : ℂ) • a
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hane)
  have hb : 0 ≤ b := smul_nonneg (Complex.zero_le_real.mpr hr.le) hapos
  have hbn : ‖b‖ ≤ 1 := by
    change ‖(r : ℂ) • a‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      show r * ‖a‖ = 1 from inv_mul_cancel₀ (norm_ne_zero_iff.mpr hane)]
  have hb₁ : b ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg b hb).mp hbn
  have hφb : φ b = 0 := by
    change φ ((r : ℂ) • a) = 0
    rw [map_smul, hφ, smul_zero]
  let Z := embedding M q hq b
  have hZ₀ : 0 ≤ Z := by simpa only [map_zero] using OrderHomClass.mono (embedding M q hq) hb
  have hZ₁ : Z ≤ q := calc
    Z ≤ embedding M q hq (1 : C.toStarSubalgebra) := OrderHomClass.mono (embedding M q hq) hb₁
    _ = q := embedding_unit M q hq
  have heval : Z.val ξ = includeRange D (b.val η) := rfl
  have hZφ : vectorMass M {ξ} Z = 0 := by
    unfold vectorMass
    rw [Finset.sum_singleton]
    calc
      _ = (⟪ξ, Z.val ξ⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      _ = (⟪D.inclusion η, D.inclusion (b.val η)⟫_ℂ).re := by
        change (⟪ξ, Z.val ξ⟫_ℂ).re = (⟪includeRange D η, includeRange D (b.val η)⟫_ℂ).re
        rw [heval, hi]
      _ = 0 := by
        rw [LinearIsometry.inner_map_map]
        exact congrArg Complex.re hφb
  have hbz := embedding_injective M q hq
    (show embedding M q hq b = embedding M q hq 0 by
      rw [map_zero]; exact eq_zero_of_vectorMass_eq_zero M {ξ} hZ₀ hZ₁ hZφ)
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  exact hane ((smul_eq_zero.mp hbz).resolve_left hz)

/-- Every nonzero projection contains an explicitly σ-finite corner;
the projection need not be central. -/
theorem exists_sigmaFinite_below (M : VonNeumannAlgebra H) (p : M.toStarSubalgebra)
    (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ (q : M.toStarSubalgebra) (hq : IsStarProjection q),
      q ≠ 0 ∧ p * q = q ∧ HasFaithfulNormalState (corner M q hq) := by
  classical
  have hne : ∃ x : H, p.val x ≠ 0 := by
    by_contra! h
    exact hp0 (Subtype.ext (ContinuousLinearMap.ext fun x => h x))
  obtain ⟨x, hx⟩ := hne
  let ξ := (‖p.val x‖⁻¹ : ℂ) • p.val x
  have hξ : ‖ξ‖ = 1 := norm_smul_inv_norm hx
  have hpξ : p.val ξ = ξ := by
    change p.val ((‖p.val x‖⁻¹ : ℂ) • p.val x) = ξ
    rw [map_smul]
    exact congrArg ((‖p.val x‖⁻¹ : ℂ) • ·) (DFunLike.congr_fun (congrArg Subtype.val hp.isIdempotentElem.eq) x)
  let q := support M {ξ}
  have hq : IsStarProjection q := by
    rw [isStarProjection_iff']
    have h := support_isProjection M {ξ}
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  have hq0 : q ≠ 0 := by
    intro h
    have hz := support_apply_of_mem M (Finset.mem_singleton_self ξ)
    change q.val ξ = ξ at hz
    rw [h] at hz
    have hzero : ξ = 0 := hz.symm
    rw [hzero, norm_zero] at hξ
    exact zero_ne_one hξ
  exact ⟨q, hq, hq0, singleton_below M p hp hpξ, hasFaithfulNormalState_singleton M hξ hq⟩

end ExpectationGap.SigmaFiniteProjectionCorner
