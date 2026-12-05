import DecreasingEffectsConverge
import NormalAveragingRowBound
import NormalAveragingScalarWindow
import UltraweakOperations

/-!
# Uniform scalar decay of normal one-sided finite-column averages

The columns have arbitrary finite lengths. A single row-amplification
bound controls all window observations, and the decreasing net need not be
sequentially cofinal. The scalar test is a bounded functional on the
represented operators whose restriction to the target is ultraweakly
continuous. No converse criterion for normality is used here.
-/

noncomputable section

open Filter
open scoped Topology BigOperators InnerProductSpace

namespace ExpectationGap.NormalAveragingUniform

open ExpectationGap.ConcreteVectorState
open ExpectationGap.DecreasingEffects
open ExpectationGap.UltraweakOperations
open ExpectationGap.NormalAveragingRowBound
open ExpectationGap.NormalAveragingWindow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N P : VonNeumannAlgebra H}

/-- A finite normalized column of the represented range algebra. -/
structure FiniteColumn (P : VonNeumannAlgebra H) where
  length : ℕ
  entry : Fin length → P.toStarSubalgebra
  gram_one : ∑ i, star (entry i) * entry i = 1

/-- The represented inclusion, keeping the same bounded operator. -/
def included (hPN : P ≤ N) (x : P.toStarSubalgebra) : N.toStarSubalgebra :=
  ⟨x.val, hPN x.property⟩

/-- The right finite-column average `Σᵢ q(x aᵢ*) aᵢ`. -/
def average (hPN : P ≤ N) (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (a : FiniteColumn P) (x : N.toStarSubalgebra) : P.toStarSubalgebra :=
  ∑ i, q (x * included hPN (star (a.entry i))) * a.entry i

theorem average_val (hPN : P ≤ N) (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (a : FiniteColumn P) (x : N.toStarSubalgebra) :
    (average hPN q a x).val = ∑ i, (q (x * included hPN (star (a.entry i)))).val * (a.entry i).val := by
  change P.toStarSubalgebra.subtype (∑ i, q (x * included hPN (star (a.entry i))) * a.entry i) = _
  simp only [map_sum, map_mul]
  rfl

@[simp] theorem average_zero (hPN : P ≤ N) (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (a : FiniteColumn P) : average hPN q a 0 = 0 := by simp [average]

theorem average_sub (hPN : P ≤ N) (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (a : FiniteColumn P) (x y : N.toStarSubalgebra) :
    average hPN q a (x - y) = average hPN q a x - average hPN q a y := by
  simp [average, sub_mul, map_sub, Finset.sum_sub_distrib]

/-- The precise one-row amplification assumption needed by the proof.
A uniform cb bound for finite rectangles implies this by taking one row. -/
def RowAmplificationBound (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (s : I → N.toStarSubalgebra),
    ‖row (fun i => (q (s i)).val)‖ ≤ C * ‖row (fun i => (s i).val)‖

/-- The rectangular amplification bound measured in the genuine finite Hilbert sums. -/
def RectangularAmplificationBound (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (C : ℝ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (s : I → J → N.toStarSubalgebra),
    ‖ExpectationGap.RectangularObservation.rectangle (fun i j => (q (s i j)).val)‖ ≤
      C * ‖ExpectationGap.RectangularObservation.rectangle (fun i j => (s i j).val)‖

theorem rowAmplificationBound_of_rectangular
    (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) {C : ℝ}
    (hq : RectangularAmplificationBound q C) : RowAmplificationBound q C := by
  intro I _ s
  rw [norm_row_eq_rectangle, norm_row_eq_rectangle]
  exact hq Unit I (fun _ => s)

private theorem continuous_ultraweak_finset_sum {X I : Type*} [TopologicalSpace X]
    (f : I → X → P.toStarSubalgebra) (s : Finset I)
    (hf : ∀ i, Continuous[inferInstance, ultraweakTopology P] (fun x => normToWOT P (f i x))) :
    Continuous[inferInstance, ultraweakTopology P] (fun x => normToWOT P (∑ i ∈ s, f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (@continuous_const X (WOTCarrier P) inferInstance (ultraweakTopology P) (normToWOT P 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact continuous_ultraweak_add_of P (hf i) ih

/-- Every fixed finite-column average of an ultraweakly continuous map
is ultraweakly continuous, using only separate multiplication. -/
theorem continuous_ultraweak_average (hPN : P ≤ N)
    (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X)))) (a : FiniteColumn P) :
    Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (average hPN q a (wotToNorm N X))) := by
  let _ : TopologicalSpace (WOTCarrier N) := ultraweakTopology N
  unfold average
  apply continuous_ultraweak_finset_sum
  intro i
  let r : WOTCarrier N → WOTCarrier N :=
    fun X => normToWOT N (wotToNorm N X * included hPN (star (a.entry i)))
  let f : WOTCarrier N → WOTCarrier P := fun X => normToWOT P (q (wotToNorm N X))
  let s : WOTCarrier P → WOTCarrier P := fun X => normToWOT P (wotToNorm P X * a.entry i)
  have hr := continuous_ultraweak_mul_right N (included hPN (star (a.entry i)))
  have hs := continuous_ultraweak_mul_right P (a.entry i)
  exact @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology P) (ultraweakTopology P)
    (f ∘ r) s hs
    (@Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology N) (ultraweakTopology P)
      r f hq hr)

/-- Finite scalar observations of the window differences have a common
square budget, obtained from the telescoped positive gaps and the row test. -/
theorem window_square_bound {ι : Type*} [Preorder ι] (hPN : P ≤ N)
    (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (e : ι → N.toStarSubalgebra) (he : Antitone e) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1)
    {n : ℕ} (u : Fin (n + 1) → ι) (hu : Monotone u) (col : Fin n → FiniteColumn P) :
    ∑ j : Fin n, ‖ψ (average hPN q (col j) (e (u j.castSucc) - e (u j.succ))).val‖ ^ 2
      ≤ (‖ψ‖ * C) ^ 2 := by
  let I (j : Fin n) := Fin (col j).length
  let a (j : Fin n) (i : I j) := ((col j).entry i).val
  let t (ji : Sigma I) : N.toStarSubalgebra :=
    (e (u ji.1.castSucc) - e (u ji.1.succ)) * included hPN (star ((col ji.1).entry ji.2))
  let b (ji : Sigma I) := (q (t ji)).val
  have ha (j : Fin n) : ∑ i : I j, star (a j i) * a j i = 1 := by
    have hw := congrArg (fun X : P.toStarSubalgebra => P.toStarSubalgebra.subtype X)
      (col j).gram_one
    simpa only [map_sum, map_mul, map_star, map_one, StarSubalgebra.subtype_apply, a] using hw
  have hb : ‖row b‖ ≤ C * ‖gapRow (fun j => (e (u j.castSucc)).val - (e (u j.succ)).val) a‖ :=
    hrow (Sigma I) t
  have hsum := square_observation_of_effect_windows (fun i => (e i).val)
    (fun _ _ hij => he hij) u hu (he0 _) (he1 _) a b ha ψ hC hb
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [average_val]
  rfl

/-- Uniform decay against a bounded scalar functional whose restriction to
the target is continuous for the concrete ultraweak topology. -/
theorem tendstoUniformly_average_zero {ι : Type*} [Preorder ι] {l : Filter ι}
    (htail : ∀ i, ∀ᶠ j in l, i ≤ j) (hPN : P ≤ N)
    (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X))))
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C)
    (ψ : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology P, inferInstance] (fun X : WOTCarrier P => ψ X.val.toCLM))
    (e : ι → N.toStarSubalgebra) (he : Antitone e) (he1 : ∀ i, e i ≤ 1)
    (hglb : IsGLB (Set.range e) 0) :
    TendstoUniformly (fun i a => ψ (average hPN q a (e i)).val) (fun _ => 0) l := by
  let g (a : FiniteColumn P) (i : ι) := ψ (average hPN q a (e i)).val
  have hzero (a : FiniteColumn P) : Tendsto (g a) l (𝓝 0) := by
    have hdecreasing := tendsto_ultraweak_zero_of_isGLB N e (Eventually.of_forall he1)
      (fun i => (htail i).mono fun _j hij => he hij) hglb
    have hc : Continuous[ultraweakTopology N, inferInstance]
        (fun X : WOTCarrier N => ψ (average hPN q a (wotToNorm N X)).val) :=
      @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology P) inferInstance
        (fun X => normToWOT P (average hPN q a (wotToNorm N X))) (fun Y => ψ Y.val.toCLM)
        hψ (continuous_ultraweak_average hPN q hq a)
    have h := (@Continuous.tendsto _ _ (ultraweakTopology N) inferInstance _ hc
      (normToWOT N 0)).comp hdecreasing
    change Tendsto (g a) l (𝓝 (ψ (average hPN q a 0).val)) at h
    rw [average_zero] at h
    change Tendsto (g a) l (𝓝 (ψ 0)) at h
    simpa only [map_zero] using h
  have hbudget : HasWindowSquareBound g ((‖ψ‖ * C) ^ 2) := by
    intro n u a hu
    have hdiff (j : Fin n) :
        ψ (average hPN q (a j) (e (u j.castSucc) - e (u j.succ))).val =
          g (a j) (u j.castSucc) - g (a j) (u j.succ) := by
      rw [average_sub]
      change ψ ((average hPN q (a j) (e (u j.castSucc))).val -
        (average hPN q (a j) (e (u j.succ))).val) = _
      exact map_sub ψ _ _
    simpa only [hdiff] using
      window_square_bound hPN q hC hrow ψ e he (fun i => hglb.1 (Set.mem_range_self i)) he1 u hu a
  exact tendstoUniformly_zero htail g hzero hbudget

/-- A general bounded ambient vector coefficient, in the second-variable-linear convention. -/
def vectorTest (x y : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)

theorem continuous_ultraweak_vectorTest (P : VonNeumannAlgebra H) (x y : H) :
    Continuous[ultraweakTopology P, inferInstance] (fun T : WOTCarrier P => vectorTest x y T.val.toCLM) := by
  have h : Continuous (fun T : H →WOT[ℂ] H => ⟪y, T x⟫_ℂ) :=
    ContinuousLinearMapWOT.continuous_inner_apply continuous_id x y
  exact @Continuous.comp _ _ _ (ultraweakTopology P) inferInstance inferInstance
    (fun T : WOTCarrier P => T.val) _ h (continuous_ultraweak_to_ambient_wot P)

/-- In particular, convergence is uniform over all normalized columns for
each vector coefficient on the target. -/
theorem tendstoUniformly_vector_average_zero_atTop {ι : Type*} [Preorder ι] (hPN : P ≤ N)
    (q : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hq : Continuous[ultraweakTopology N, ultraweakTopology P]
      (fun X : WOTCarrier N => normToWOT P (q (wotToNorm N X))))
    {C : ℝ} (hC : 0 ≤ C) (hrow : RowAmplificationBound q C) (x y : H)
    (e : ι → N.toStarSubalgebra) (he : Antitone e) (he1 : ∀ i, e i ≤ 1)
    (hglb : IsGLB (Set.range e) 0) :
    TendstoUniformly (fun i a => ⟪y, (average hPN q a (e i)).val x⟫_ℂ) (fun _ => 0) atTop :=
  tendstoUniformly_average_zero eventually_ge_atTop hPN q hq hC hrow
    (vectorTest x y) (continuous_ultraweak_vectorTest P x y) e he he1 hglb

end ExpectationGap.NormalAveragingUniform
