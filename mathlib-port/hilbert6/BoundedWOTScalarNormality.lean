import ConcretePredualApproximation
import ConcretePredualRepresentation

/-!
# Full ultraweak scalar continuity from bounded-ball weak continuity

A bounded linear functional on a concrete von Neumann algebra that is
WOT-continuous at zero on the operator-norm unit ball satisfies mixed
norm/SOT bounds with arbitrarily small norm term. The checked concrete
predual approximation gives full ultraweak continuity via those bounds.
-/

noncomputable section

open Set Filter Topology
open scoped Classical InnerProductSpace

namespace Candidate2BoundedWOTScalar

open ExpectationGap.ConcreteVectorState
open ExpectationGap.ConcretePredualApproximation ExpectationGap.ConcretePredualRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unit norm ball of the concrete vN algebra with the inherited WOT. -/
abbrev UnitBall (M : VonNeumannAlgebra H) :=
  {T : WOTCarrier M // ‖T.val.toCLM‖ ≤ (1 : ℝ)}

def ballPoint (M : VonNeumannAlgebra H) (T : M.toStarSubalgebra) (hT : ‖T‖ ≤ 1) :
    UnitBall M :=
  ⟨normToWOT M T, hT⟩

def ballZero (M : VonNeumannAlgebra H) : UnitBall M :=
  ballPoint M 0 (by rw [norm_zero]; exact zero_le_one)

/-- The finitely many WOT tests can be replaced by finitely many vector probes,
rescaled to a single strict threshold 1. -/
theorem exists_vector_tests_on_ball
    (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ContinuousAt (fun T : UnitBall M => f (wotToNorm M T.val)) (ballZero M))
    (η : ℝ) (hη : 0 < η) :
    ∃ (n : ℕ) (x : Fin n → H), ∀ (T : M.toStarSubalgebra), ‖T‖ ≤ 1 →
      (∀ i, ‖T.val (x i)‖ < 1) → ‖f T‖ < η := by
  let D := H × StrongDual ℂ H
  let p : UnitBall M → WOTCarrier M := Subtype.val
  let q : WOTCarrier M → (H →WOT[ℂ] H) := Subtype.val
  let g : (H →WOT[ℂ] H) → D → ℂ := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  let e := g ∘ (q ∘ p)
  have hp : IsInducing p := ⟨rfl⟩
  have hq : IsInducing q := ⟨rfl⟩
  have hg : IsInducing g := ContinuousLinearMapWOT.isInducing_inducingFn
  have he : IsInducing e := hg.comp (hq.comp hp)
  have he0 : e (ballZero M) = 0 := by
    ext k
    change k.2 (0 : H) = 0
    exact map_zero _
  have hn : {T : UnitBall M | ‖f (wotToNorm M T.val)‖ < η} ∈ 𝓝 (ballZero M) := by
    have h0 : f (wotToNorm M (ballZero M).val) = 0 := f.map_zero
    have h : ((fun T : UnitBall M => f (wotToNorm M T.val)) ⁻¹' Metric.ball 0 η) ∈
        𝓝 (ballZero M) := by
      apply hf
      change _ ∈ 𝓝 (f (wotToNorm M (ballZero M).val))
      rw [h0]
      exact Metric.ball_mem_nhds _ hη
    simpa only [Metric.ball, preimage_ofPred_eq, dist_zero_right] using h
  rw [he.nhds_eq_comap, he0] at hn
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hn
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨S, V, hV, hUV⟩ := hU
  have hd (i : S) : ∃ δ > 0, Metric.ball (0 : ℂ) δ ⊆ V i :=
    Metric.mem_nhds_iff.mp (hV i)
  choose δ hδ hδV using hd
  let n := Fintype.card S
  let k : Fin n ≃ S := (Fintype.equivFin S).symm
  let x (i : Fin n) : H := (((‖(k i).val.2‖ / δ (k i) : ℝ) : ℂ)) • (k i).val.1
  refine ⟨n, x, ?_⟩
  intro T hT hx
  let t := ballPoint M T hT
  change t ∈ {s : UnitBall M | ‖f (wotToNorm M s.val)‖ < η}
  apply hsub
  change e t ∈ U
  apply hUV
  intro j hj
  let j' : S := ⟨j, hj⟩
  let i := k.symm j'
  have hi : k i = j' := k.apply_symm_apply j'
  apply hδV j'
  rw [Metric.mem_ball, dist_zero_right]
  change ‖j.2 (T.val j.1)‖ < δ j'
  have hx' : (‖j.2‖ / δ j') * ‖T.val j.1‖ < 1 := by
    have hx_i := hx i
    dsimp only [x] at hx_i
    rw [hi, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hδ j').le)] at hx_i
    exact hx_i
  apply (j.2.le_opNorm _).trans_lt
  rwa [div_mul_eq_mul_div, div_lt_iff₀ (hδ j'), one_mul] at hx'

/-- Homogeneity converts unit-ball vector tests to the precise mixed
global estimate for predual approximation. -/
theorem mixed_bounds_of_wotUnitBall
    (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ContinuousAt (fun T : UnitBall M => f (wotToNorm M T.val)) (ballZero M)) :
    ∀ η > 0, ∃ (n : ℕ) (x : Fin n → H) (κ : ℝ), 0 ≤ κ ∧
      ∀ T : M.toStarSubalgebra, ‖f T‖ ≤ η * ‖T‖ + κ * ∑ i, ‖T.val (x i)‖ := by
  intro η hη
  obtain ⟨n, x, hx⟩ := exists_vector_tests_on_ball M f hf η hη
  refine ⟨n, x, 2 * η, by positivity, ?_⟩
  intro T
  let s := ∑ i, ‖T.val (x i)‖
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hT : T = 0
  · simp only [hT, map_zero, norm_zero, mul_zero, zero_add]
    positivity
  have hp : 0 < ‖T‖ := norm_pos_iff.mpr hT
  let r := max ‖T‖ (2 * s)
  have hr : 0 < r := hp.trans_le (le_max_left _ _)
  let c : ℂ := (r⁻¹ : ℝ)
  have hc : ‖c‖ = r⁻¹ :=
    Complex.norm_real _ |>.trans (Real.norm_of_nonneg (inv_nonneg.mpr hr.le))
  have hnorm : ‖c • T‖ ≤ 1 := by
    rw [norm_smul, hc, inv_mul_eq_div, div_le_iff₀ hr, one_mul]
    exact le_max_left _ _
  have hprobe (i : Fin n) : ‖(c • T).val (x i)‖ < 1 := by
    change ‖c • T.val (x i)‖ < 1
    rw [norm_smul, hc, inv_mul_eq_div, div_lt_iff₀ hr, one_mul]
    have hi : ‖T.val (x i)‖ ≤ s :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hs' : 2 * s ≤ r := le_max_right _ _
    linarith
  have h := hx (c • T) hnorm hprobe
  rw [map_smul, norm_smul, hc, inv_mul_eq_div, div_lt_iff₀ hr] at h
  calc
    ‖f T‖ ≤ η * r := h.le
    _ ≤ η * (‖T‖ + 2 * s) := mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (norm_nonneg _))) hη.le
    _ = _ := by change _ = η * ‖T‖ + (2 * η) * s; ring

/-- Full ultraweak continuity of a bounded scalar functional follows
from its local WOT continuity on the norm unit ball. -/
theorem continuous_ultraweak_of_wotUnitBall
    (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ContinuousAt (fun T : UnitBall M => f (wotToNorm M T.val)) (ballZero M)) :
    Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => f (wotToNorm M T)) :=
  continuous_ultraweak_of_mem_coefficientSpan_closure M f
    (mem_closure_of_mixed_bounds M f (mixed_bounds_of_wotUnitBall M f hf))

end Candidate2BoundedWOTScalar

#print axioms Candidate2BoundedWOTScalar.exists_vector_tests_on_ball
#print axioms Candidate2BoundedWOTScalar.mixed_bounds_of_wotUnitBall
#print axioms Candidate2BoundedWOTScalar.continuous_ultraweak_of_wotUnitBall
