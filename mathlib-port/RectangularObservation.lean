import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Topology.Semicontinuity.Basic

/-! The topology of finite rectangular operator observations in the
column-averaging proof. The norm tested here is the genuine operator norm
for maps between finite Hilbert ℓ²-sums. -/

open Set
open scoped BigOperators InnerProductSpace

namespace ExpectationGap.RectangularObservation

section NormTest

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The genuine operator-norm inequality is an intersection of vector
coefficient inequalities. No assumption of norm attainment is used. -/
theorem opNorm_le_iff_coefficients {T : E →WOT[ℂ] F} {r : ℝ} (hr : 0 ≤ r) :
    ‖T.toCLM‖ ≤ r ↔ ∀ u : E, ∀ v : F, ‖⟪v, T u⟫_ℂ‖ ≤ r * ‖u‖ * ‖v‖ := by
  constructor
  · intro h u v
    calc
      ‖⟪v, T u⟫_ℂ‖ ≤ ‖v‖ * ‖T u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (r * ‖u‖) :=
        mul_le_mul_of_nonneg_left (T.toCLM.le_of_opNorm_le h u) (norm_nonneg _)
      _ = r * ‖u‖ * ‖v‖ := mul_comm _ _
  · intro h
    refine T.toCLM.opNorm_le_bound hr fun u => ?_
    change ‖T u‖ ≤ r * ‖u‖
    by_cases hu : T u = 0
    · simp only [hu, norm_zero]
      exact mul_nonneg hr (norm_nonneg _)
    · have ht := h u (T u)
      rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at ht
      exact le_of_mul_le_mul_right ht (norm_pos_iff.mpr hu)

/-- A sublevel set of the operator norm of weak-operator coordinates is closed. -/
theorem isClosed_opNorm_le [CompleteSpace F] (r : ℝ) :
    IsClosed {T : E →WOT[ℂ] F | ‖T.toCLM‖ ≤ r} := by
  by_cases hr : 0 ≤ r
  · simp only [opNorm_le_iff_coefficients hr, Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le
      (ContinuousLinearMapWOT.continuous_inner_apply continuous_id u v).norm continuous_const
  · have he : {T : E →WOT[ℂ] F | ‖T.toCLM‖ ≤ r} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun T h => hr ((norm_nonneg T.toCLM).trans h)
    rw [he]
    exact isClosed_empty

/-- The genuine operator norm, as a real-valued WOT observable. -/
theorem lowerSemicontinuous_opNorm [CompleteSpace F] :
    LowerSemicontinuous (fun T : E →WOT[ℂ] F => ‖T.toCLM‖) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr isClosed_opNorm_le

end NormTest

section Rectangle

variable {m n E F : Type*} [Fintype n]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite rectangular array of bounded operators, acting on the
Hilbert ℓ²-sums. In row i it sends u to Σⱼ Aᵢⱼuⱼ. -/
noncomputable def rectangle (A : m → n → E →L[ℂ] F) :
    (PiLp 2 fun _ : n => E) →L[ℂ] (PiLp 2 fun _ : m => F) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : m => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, (A i j).comp (PiLp.proj 2 _ j))

@[simp] theorem rectangle_apply (A : m → n → E →L[ℂ] F)
    (u : PiLp 2 fun _ : n => E) (i : m) :
    rectangle A u i = ∑ j, A i j (u j) := by
  change (∑ j, (A i j).comp (PiLp.proj 2 (fun _ : n => E) j)) u = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- Realize a rectangular array of WOT operators as a single WOT operator. -/
noncomputable def rectangleWOT (A : m → n → E →WOT[ℂ] F) :
    (PiLp 2 fun _ : n => E) →WOT[ℂ] (PiLp 2 fun _ : m => F) :=
  .ofCLM (rectangle fun i j => (A i j).toCLM)

variable [Fintype m]

/-- A coefficient of a rectangular realization is a finite sum of entry
coefficients tested at the fixed components uⱼ and vᵢ. -/
theorem rectangleWOT_inner (A : m → n → E →WOT[ℂ] F)
    (u : PiLp 2 fun _ : n => E) (v : PiLp 2 fun _ : m => F) :
    ⟪v, rectangleWOT A u⟫_ℂ = ∑ i, ∑ j, ⟪v i, A i j (u j)⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [rectangleWOT, ContinuousLinearMapWOT.ofCLM_apply, rectangle_apply,
    ContinuousLinearMapWOT.toCLM_apply, inner_sum]

variable [CompleteSpace F]

/-- A finite rectangular realization is WOT continuous from entrywise WOT. -/
theorem continuous_rectangleWOT :
    Continuous (rectangleWOT : (m → n → E →WOT[ℂ] F) → _) := by
  refine ContinuousLinearMapWOT.continuous_iff.mpr fun u v => ?_
  simp_rw [rectangleWOT_inner]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ContinuousLinearMapWOT.continuous_inner_apply
      ((continuous_apply j).comp (continuous_apply i)) (u j) (v i)

/-- One rectangular observation depends lower semicontinuously on its
WOT entries, even after restriction by a fixed bounded right factor. -/
theorem lowerSemicontinuous_rectangleNorm_comp {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (q : G →L[ℂ] (PiLp 2 fun _ : n => E)) :
    LowerSemicontinuous
      (fun A : m → n → E →WOT[ℂ] F => ‖(rectangleWOT A).toCLM.comp q‖) := by
  have h : Continuous (fun A : m → n → E →WOT[ℂ] F =>
      ContinuousLinearMapWOT.ofCLM ((rectangleWOT A).toCLM.comp q)) := by
    refine ContinuousLinearMapWOT.continuous_iff.mpr fun u v => ?_
    exact ContinuousLinearMapWOT.continuous_inner_apply continuous_rectangleWOT (q u) v
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  exact (isClosed_opNorm_le r).preimage h

/-- In particular, the full rectangular operator norm is lower
semicontinuous for entrywise WOT. -/
theorem lowerSemicontinuous_rectangleNorm :
    LowerSemicontinuous (fun A : m → n → E →WOT[ℂ] F => ‖(rectangleWOT A).toCLM‖) := by
  simpa using
    (lowerSemicontinuous_rectangleNorm_comp (E := E) (F := F) (m := m) (n := n)
      (ContinuousLinearMap.id ℂ _))

end Rectangle

/-- The real supremum of nonempty, pointwise bounded lower-semicontinuous
observations is again lower semicontinuous. This version covers the
localized matrix-norm supremum without using a complete lattice of reals. -/
theorem lowerSemicontinuous_real_iSup {Y ι : Type*} [TopologicalSpace Y] [Nonempty ι]
    (obs : ι → Y → ℝ) (hobs : ∀ i, LowerSemicontinuous (obs i))
    (hbdd : ∀ y, BddAbove (Set.range fun i => obs i y)) :
    LowerSemicontinuous (fun y => ⨆ i, obs i y) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  have he : (fun y => ⨆ i, obs i y) ⁻¹' Set.Iic r = ⋂ i, obs i ⁻¹' Set.Iic r := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
    exact ⟨fun h i => (le_ciSup (hbdd y) i).trans h, ciSup_le⟩
  rw [he]
  exact isClosed_iInter fun i => (hobs i).isClosed_preimage r

end ExpectationGap.RectangularObservation
