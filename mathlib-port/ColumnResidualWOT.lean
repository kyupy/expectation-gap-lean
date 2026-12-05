import Mathlib.Data.Matrix.Mul
import CentralSupportSOT
import RectangularObservation

/-! Strongly null localized right factors make uniformly bounded
left factors vanish in WOT, including after finite Hilbert amplification. -/

open Filter Set ContinuousLinearMap
open scoped BigOperators Topology InnerProductSpace

namespace ExpectationGap.ColumnResidualWOT

variable {α E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A uniformly bounded family of left factors preserves strong convergence
to zero of a varying right factor. The conclusion is pointwise norm. -/
theorem tendsto_comp_apply_zero {l : Filter α} {C : ℝ}
    (A : α → F →L[ℂ] G) (B : α → E →L[ℂ] F)
    (hA : ∀ᶠ a in l, ‖A a‖ ≤ C) (hB : ∀ x, Tendsto (fun a => B a x) l (𝓝 0))
    (x : E) : Tendsto (fun a => A a (B a x)) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun a => C * ‖B a x‖) ?_ ?_
  · exact hA.mono fun a ha => (A a).le_of_opNorm_le ha (B a x)
  · have hBn : Tendsto (fun a => ‖B a x‖) l (𝓝 ‖(0 : F)‖) :=
      (continuous_norm.tendsto (0 : F)).comp (hB x)
    simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul hBn

variable [CompleteSpace G]

/-- In particular, these products vanish in the weak operator topology. -/
theorem tendsto_wot_comp_zero {l : Filter α} {C : ℝ}
    (A : α → F →L[ℂ] G) (B : α → E →L[ℂ] F)
    (hA : ∀ᶠ a in l, ‖A a‖ ≤ C) (hB : ∀ x, Tendsto (fun a => B a x) l (𝓝 0)) :
    Tendsto (fun a => ContinuousLinearMapWOT.ofCLM ((A a).comp (B a))) l (𝓝 0) := by
  refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y => ?_
  have h : Continuous (fun g : G => ⟪y, g⟫_ℂ) := continuous_const.inner continuous_id
  simpa [Function.comp_def] using (h.tendsto (0 : G)).comp (tendsto_comp_apply_zero A B hA hB x)

/-- Removing a weakly vanishing residual leaves the same weak limit. A
uniform norm bound on the remaining term therefore bounds the limit. -/
theorem opNorm_le_of_wot_residual {l : Filter α} [NeBot l] {C : ℝ}
    {U R : α → E →WOT[ℂ] G} {T : E →WOT[ℂ] G}
    (hU : Tendsto U l (𝓝 T)) (hR : Tendsto R l (𝓝 0))
    (hcap : ∀ᶠ a in l, ‖(U a - R a).toCLM‖ ≤ C) : ‖T.toCLM‖ ≤ C := by
  have hlim : Tendsto (fun a => U a - R a) l (𝓝 T) := by simpa using hU.sub hR
  exact (ExpectationGap.RectangularObservation.isClosed_opNorm_le C).mem_of_tendsto hlim hcap

section Diagonal

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype J] [DecidableEq J]

/-- The constant diagonal, realized on the genuine finite Hilbert sum. -/
noncomputable def hilbertDiagonal (b : H →L[ℂ] H) :
    (PiLp 2 fun _ : J => H) →L[ℂ] (PiLp 2 fun _ : J => H) :=
  ExpectationGap.RectangularObservation.rectangle (fun i j => Matrix.diagonal (fun _ : J => b) i j)

@[simp] theorem hilbertDiagonal_apply (b : H →L[ℂ] H) (x : PiLp 2 fun _ : J => H) (j : J) :
    hilbertDiagonal b x j = b (x j) := by
  rw [hilbertDiagonal, ExpectationGap.RectangularObservation.rectangle_apply]
  simp only [Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · simp

/-- Finite Hilbert amplification preserves strong convergence to zero. -/
theorem tendsto_hilbertDiagonal_apply_zero {l : Filter α} (B : α → H →L[ℂ] H)
    (hB : ∀ x, Tendsto (fun a => B a x) l (𝓝 0)) (x : PiLp 2 fun _ : J => H) :
    Tendsto (fun a => hilbertDiagonal (B a) x) l (𝓝 0) := by
  have hr : Tendsto (fun a j => B a (x j)) l (𝓝 (0 : J → H)) :=
    tendsto_pi_nhds.mpr fun j => hB (x j)
  let e := PiLp.continuousLinearEquiv 2 ℂ fun _ : J => H
  have ht := (e.symm.continuous.tendsto (0 : J → H)).comp hr
  rw [map_zero] at ht
  have he : (fun a => hilbertDiagonal (B a) x) = e.symm ∘ (fun a j => B a (x j)) := by
    funext a
    apply (WithLp.ext_iff 2).mpr
    funext j
    exact hilbertDiagonal_apply _ _ _
  exact he.symm ▸ ht

variable [CompleteSpace H]

/-- The exact right residual factor from a central-support cover tends
to zero weakly after multiplication by any bounded left family of blocks. -/
theorem finiteResidual_diagonal_comp_tendsto_wot {C : Set (H →L[ℂ] H)} {z : H →L[ℂ] H}
    (hcube : ∀ v ∈ C, v * star v * v = v)
    (horth : C.Pairwise fun v w => (star v * v) * (star w * w) = 0)
    (hz : IsStarProjection z) (hCz : ExpectationGap.CentralSupport.coverProjection C = z)
    (A : Finset C → (PiLp 2 fun _ : J => H) →L[ℂ] G) {K : ℝ}
    (hA : ∀ᶠ F in atTop, ‖A F‖ ≤ K) :
    Tendsto (fun F => ContinuousLinearMapWOT.ofCLM ((A F).comp
      (hilbertDiagonal ((1 - ExpectationGap.CentralSupport.finiteSupport C F) * z))))
      atTop (𝓝 0) :=
  tendsto_wot_comp_zero A _ hA (tendsto_hilbertDiagonal_apply_zero
    (fun F => (1 - ExpectationGap.CentralSupport.finiteSupport C F) * z)
    (ExpectationGap.CentralSupport.finiteResidual_tendsto_zero hcube horth hz hCz))

end Diagonal
end ExpectationGap.ColumnResidualWOT
