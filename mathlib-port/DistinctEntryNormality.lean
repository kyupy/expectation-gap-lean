import CommonExtractionLimits
import ConcreteScalarOrderNormality
import NormalAveragingLimit
import ColumnRectangularBound
import LocalizedColumnBound

/-! Distinct signed entry budgets control scalar windows, and hence the
normality of the pointwise WOT limits of both extraction stages. -/

open Set Filter ContinuousLinearMap
open scoped Topology BigOperators Matrix InnerProductSpace CStarAlgebra

set_option maxHeartbeats 850000

namespace ExpectationGap.DistinctEntryNormality
open NormalAveragingRowBound ConcreteVectorState DecreasingEffects
  DistinctExtractionWindows ConcreteScalarOrderNormality NormalAveragingLimit
  RectangularObservation ColumnRectangularBound CommonExtractionLimits Candidate2Hermitian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem norm_row_of_sq_le {J : Type*} [Fintype J] (d : J → Op)
    (h₀ : ∀ j, 0 ≤ d j) (h₂ : ∑ j, (d j) ^ 2 ≤ 1) : ‖row d‖ ≤ 1 := by
  have hd (j : J) : star (d j) = d j := (IsSelfAdjoint.of_nonneg (h₀ j)).star_eq
  have hG : (row d).comp (row d).adjoint = ∑ j, d j ^ 2 := by
    rw [adjoint_row, row_comp_column]
    simp only [hd, pow_two]
  have hN : ‖∑ j, (d j) ^ 2‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (Finset.sum_nonneg fun j _ => by
      simpa only [pow_two, hd j] using star_mul_self_nonneg (d j))).mpr h₂
  have hh := norm_adjoint_comp_self (row d).adjoint
  rw [adjoint_adjoint, hG, LinearIsometryEquiv.norm_map] at hh
  apply (sq_le_sq₀ (norm_nonneg (row d)) zero_le_one).mp
  rw [pow_two, ← hh, one_pow]
  exact hN

private theorem norm_star_row {J : Type*} (b : J → Op) [Fintype J] :
    ‖row (fun j => star (b j))‖ = ‖column b‖ := by
  rw [← show (row (fun j => star (b j))).adjoint = column b by
    rw [adjoint_row]
    simp only [star_star]]
  symm
  exact LinearIsometryEquiv.norm_map _ _

private theorem square_observation_row {J : Type*} [Fintype J] (b : J → Op)
    (ψ : Op →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C) (hb : ‖row b‖ ≤ C) :
    ∑ j, ‖ψ (b j)‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 := by
  let e := Equiv.sigmaUnique J (fun _ => Unit)
  let b' : (Σ _ : J, Unit) → Op := fun ji => b ji.1
  have hnorm : ‖row b'‖ = ‖row b‖ := by
    rw [norm_row_eq_rectangle, norm_row_eq_rectangle]
    exact norm_rectangle_reindex (Equiv.refl Unit) e.symm (fun _ j => b j)
  have h := square_observation_le (fun (_ : J) (_ : Unit) => (1 : Op))
    (fun _ => by simp) b' ψ hC (hnorm.trans_le hb)
  simpa [observation, b'] using h

private theorem square_observation_column {J : Type*} [Fintype J] (b : J → Op)
    (ψ : Op →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C) (hb : ‖column b‖ ≤ C) :
    ∑ j, ‖ψ (b j)‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 := by
  have h := square_observation_row (fun j => star (b j)) (starConjugate ψ) hC
    ((norm_star_row b).trans_le hb)
  simpa only [starConjugate_apply, star_star, norm_star, norm_starConjugate] using h

section Windows

variable (M N : VonNeumannAlgebra H)
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra

/-- The extracted family needs its row bound only on injective index lists. -/
def HasDistinctRowBound (S : ℕ → A →L[ℂ] P) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℕ), Function.Injective r → ∀ x : Fin n → A,
    ‖row (fun j => (S (r j) (x j) : Op))‖ ≤ C * ‖row (fun j => (x j : Op))‖

/-- The column counterpart used in the second extraction stage. -/
def HasDistinctColumnBound (S : ℕ → A →L[ℂ] P) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℕ), Function.Injective r → ∀ x : Fin n → A,
    ‖column (fun j => (S (r j) (x j) : Op))‖ ≤ C * ‖column (fun j => (x j : Op))‖

private theorem has_distinct_square_budget {ι : Type*} [Preorder ι]
    (S : ℕ → A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hb : HasDistinctRowBound M N S C ∨ HasDistinctColumnBound M N S C)
    (ψ : Op →L[ℂ] ℂ) (e : ι → A) (he : Antitone e)
    (h₀ : ∀ i, 0 ≤ e i) (h₁ : ∀ i, e i ≤ 1) :
    HasDistinctWindowSquareBound (fun j i => ψ (S j (e i) : Op)) ((‖ψ‖ * C) ^ 2) := by
  intro n i a hi ha
  let d (k : Fin n) := e (i k.castSucc) - e (i k.succ)
  let b (k : Fin n) : Op := (S (a k) (d k) : Op)
  have he' : Antitone (fun i => (e i : Op)) := fun _ _ h => he h
  have hd (k : Fin n) : 0 ≤ (d k : Op) :=
    sub_nonneg.mpr (he' (hi (Fin.castSucc_le_succ k)))
  have htwo := Candidate2Telescope.adjacent_square_budget
    ((fun i => (e i : Op)) ∘ i) (he'.comp_monotone hi) (h₀ _) (h₁ _)
  have h₂ : ∑ k, (d k : Op) ^ 2 ≤ 1 := htwo.1.trans htwo.2
  have hrow : ‖row (fun k => (d k : Op))‖ ≤ 1 := norm_row_of_sq_le _ hd h₂
  have h : ∑ k, ‖ψ (b k)‖ ^ 2 ≤ (‖ψ‖ * C) ^ 2 := by
    rcases hb with hR | hCol
    · exact square_observation_row b ψ hC ((hR n a ha d).trans (mul_le_of_le_one_right hC hrow))
    · have hstar (k : Fin n) : star (d k : Op) = (d k : Op) :=
        (IsSelfAdjoint.of_nonneg (hd k)).star_eq
      have hcol : ‖column (fun k => (d k : Op))‖ ≤ 1 := by
        rw [← norm_star_row, show (fun k : Fin n => star (d k : Op)) = (fun k => (d k : Op)) from funext hstar]
        exact hrow
      exact square_observation_column b ψ hC ((hCol n a ha d).trans (mul_le_of_le_one_right hC hcol))
  have hψ (k : Fin n) : ψ (b k) =
      ψ (S (a k) (e (i k.castSucc)) : Op) - ψ (S (a k) (e (i k.succ)) : Op) := by
    change ψ (M.toStarSubalgebra.subtype (S (a k) (e (i k.castSucc) - e (i k.succ)))) = _
    rw [map_sub, map_sub, map_sub]
    rfl
  simpa only [hψ] using h

end Windows


section WOTNormality

open PointwiseWOT NormalAveragingUniform

variable (M N : VonNeumannAlgebra H)
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra

/-- Actual concrete ultraweak continuity for an algebra-valued bounded map. -/
def IsUltraweaklyContinuous (S : A →L[ℂ] P) : Prop :=
  Continuous[ultraweakTopology N, ultraweakTopology M]
    (fun T : WOTCarrier N => normToWOT M (S (wotToNorm N T)))

private theorem scalar_decay_of_entry_cluster {l : Filter ℕ} [NeBot l]
    (S : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ i, ‖S i‖ ≤ C)
    (hN : ∀ i, IsUltraweaklyContinuous M N (S i))
    (hB : HasDistinctRowBound M N S C ∨ HasDistinctColumnBound M N S C)
    (hT : Tendsto (fun i => ofBoundedLinearMap M (S i)) l (𝓝 (ofBoundedLinearMap M T)))
    (ψ : Op →L[ℂ] ℂ)
    (hψ : Continuous[ultraweakTopology M, inferInstance] (fun X : WOTCarrier M => ψ X.val.toCLM))
    {ι : Type*} [Preorder ι] (e : ι → A) (he : Antitone e) (h₁ : ∀ i, e i ≤ 1)
    (hglb : IsGLB (range e) 0) :
    Tendsto (fun i => ψ (T (e i) : Op)) atTop (𝓝 0) := by
  let g (j : ℕ) (i : ι) := ψ (S j (e i) : Op)
  have hzero (j : ℕ) : Tendsto (g j) atTop (𝓝 0) := by
    have hdecreasing := tendsto_ultraweak_zero_atTop N e he h₁ hglb
    have hc : Continuous[ultraweakTopology N, inferInstance]
        (fun X : WOTCarrier N => ψ (S j (wotToNorm N X) : Op)) :=
      @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M) inferInstance
        (fun X => normToWOT M (S j (wotToNorm N X))) (fun Y => ψ Y.val.toCLM) hψ (hN j)
    have h := (@Continuous.tendsto _ _ (ultraweakTopology N) inferInstance _ hc (normToWOT N 0)).comp
      hdecreasing
    change Tendsto (g j) atTop (𝓝 (ψ (S j 0 : Op))) at h
    simpa only [map_zero, ZeroMemClass.coe_zero] using h
  have hBudget : HasDistinctWindowSquareBound g ((‖ψ‖ * C) ^ 2) :=
    has_distinct_square_budget M N S hC hB ψ e he (fun i => hglb.1 (mem_range_self i)) h₁
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall := eventually_uniform_norm_lt_of_distinct_bound eventually_ge_atTop g hzero
    hBudget (half_pos hε)
  filter_upwards [hsmall] with i hi
  have hnorm : ∀ᶠ j in l, ‖(normToWOT M (S j (e i))).val.toCLM‖ ≤ C * ‖e i‖ :=
    Eventually.of_forall fun j => ((S j).le_opNorm (e i)).trans
      (mul_le_mul_of_nonneg_right (hcap j) (norm_nonneg _))
  have hcluster : MapClusterPt (normToWOT M (T (e i))) l
      (fun j => normToWOT M (S j (e i))) := by
    apply ClusterPt.of_le_nhds
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mp hT (e i)
  have ht := scalar_norm_le_of_mapClusterPt M ψ hψ hcluster hnorm
    (Eventually.of_forall fun j => (hi j).le)
  rw [dist_zero_right]
  exact ht.trans_lt (half_lt_self hε)

private theorem ultraweak_decay_of_entry_cluster {l : Filter ℕ} [NeBot l]
    (S : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ i, ‖S i‖ ≤ C)
    (hN : ∀ i, IsUltraweaklyContinuous M N (S i))
    (hB : HasDistinctRowBound M N S C ∨ HasDistinctColumnBound M N S C)
    (hT : Tendsto (fun i => ofBoundedLinearMap M (S i)) l (𝓝 (ofBoundedLinearMap M T)))
    {ι : Type*} [Preorder ι] (e : ι → A) (he : Antitone e)
    (h₁ : ∀ i, e i ≤ 1) (hglb : IsGLB (range e) 0) :
    Tendsto (fun i => normToWOT M (T (e i))) atTop
      (@nhds _ (ultraweakTopology M) (normToWOT M 0)) := by
  have hw : Tendsto (fun i => normToWOT M (T (e i))) atTop (𝓝 (normToWOT M 0)) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    change Tendsto (fun i => ⟪y, (T (e i) : Op) x⟫_ℂ) atTop (𝓝 ⟪y, (0 : Op) x⟫_ℂ)
    rw [zero_apply, inner_zero_right]
    exact scalar_decay_of_entry_cluster M N S T hC hcap hN hB hT
      (vectorTest x y) (continuous_ultraweak_vectorTest M x y) e he h₁ hglb
  refine tendsto_ultraweak_of_wot_of_bounded M (r := ‖T‖) hw (Eventually.of_forall fun i => ?_)
  have hli : 0 ≤ (e i : Op) := hglb.1 (Set.mem_range_self i)
  have hui : (e i : Op) ≤ 1 := h₁ i
  have hn : ‖e i‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hui hli).trans ContinuousLinearMap.norm_id_le
  exact (T.le_opNorm (e i)).trans (mul_le_of_le_one_right (norm_nonneg T) hn)

/-- Either signed shape budget suffices: ultraweakly continuous entries
have ultraweakly continuous pointwise WOT cluster maps. -/
theorem normal_of_entry_cluster {l : Filter ℕ} [NeBot l]
    (S : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ i, ‖S i‖ ≤ C)
    (hN : ∀ i, IsUltraweaklyContinuous M N (S i))
    (hB : HasDistinctRowBound M N S C ∨ HasDistinctColumnBound M N S C)
    (hT : Tendsto (fun i => ofBoundedLinearMap M (S i)) l (𝓝 (ofBoundedLinearMap M T))) :
    IsUltraweaklyContinuous M N T := by
  exact continuous_ultraweak_map_of_orderDecay N M T
    (ultraweak_decay_of_entry_cluster M N S T hC hcap hN hB hT)
    (ultraweak_decay_of_entry_cluster M N S T hC hcap hN hB hT)

end WOTNormality


section FromSignedBudget

open LocalizedColumnBound PointwiseWOT ColumnOrbit

variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra

private def unitToFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

omit [CompleteSpace H] in
private theorem norm_finOne_row {k : ℕ} (b : Fin k → Op) :
    ‖row b‖ = ‖rectangle (fun (_ : Fin 1) j => b j)‖ := by
  rw [norm_row_eq_rectangle]
  exact (norm_rectangle_reindex unitToFinOne (Equiv.refl (Fin k)) (fun (_ : Unit) j => b j)).symm

private theorem norm_finOne_column {k : ℕ} (b : Fin k → Op) :
    ‖column b‖ = ‖rectangle (fun i (_ : Fin 1) => b i)‖ := by
  rw [← norm_star_row b, norm_finOne_row]
  let X : Matrix (Fin k) (Fin 1) Op := fun i _ => b i
  have h : (rectangle fun i (_ : Fin 1) => b i).adjoint =
      rectangle (fun (_ : Fin 1) j => star (b j)) :=
    (represented_conjTranspose (StarAlgHom.id ℂ Op) X).symm
  rw [← h, LinearIsometryEquiv.norm_map]

omit [CompleteSpace H] in
private theorem norm_constant_singleton_row (b : Op) : ‖row (fun _ : Fin 1 => b)‖ = ‖b‖ := by
  let R := row (fun _ : Fin 1 => b)
  have hU (x : PiLp 2 fun _ : Fin 1 => H) : ‖x‖ = ‖x (0 : Fin 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  have hR (x : PiLp 2 fun _ : Fin 1 => H) : R x = b (x 0) := by
    simp [R]
  apply le_antisymm
  · refine R.opNorm_le_bound b.opNorm_nonneg fun x => ?_
    rw [hR, hU]
    exact b.le_opNorm _
  · refine b.opNorm_le_bound R.opNorm_nonneg fun x => ?_
    let y := WithLp.toLp 2 (fun _ : Fin 1 => x)
    have h := R.le_opNorm y
    rw [hR, hU] at h
    exact h

/-- The signed rectangular budget gives the first-stage row bounds. -/
theorem rowBound_of_entryRectangularCap
    (Q : ℕ → ℕ → A →L[ℂ] P) {C : ℝ} (hQ : HasEntryRectangularCap M N Q C) (i : ℕ) :
    HasDistinctRowBound M N (Q i) C := by
  intro n r hr x
  rw [norm_finOne_row, norm_finOne_row]
  exact hQ 1 n (fun _ => i) r (fun a b _ => Subsingleton.elim a b) hr (fun _ j => x j)

private theorem entry_opNorm_le_of_rowBound
    (Q : ℕ → ℕ → A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C) (hQ : HasEntryRectangularCap M N Q C)
    (i j : ℕ) : ‖Q i j‖ ≤ C := by
  refine (Q i j).opNorm_le_bound hC fun x => ?_
  have h := rowBound_of_entryRectangularCap M N Q hQ i 1 (fun _ => j)
    (fun a b _ => Subsingleton.elim a b) (fun _ => x)
  change ‖(Q i j x : Op)‖ ≤ C * ‖(x : Op)‖
  simpa only [norm_constant_singleton_row] using h

/-- First-stage WOT limits inherit the signed column bound at one common
column index; this is the cap needed by the second stage. -/
theorem columnBound_of_first_entry_limit
    {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (Q : ℕ → ℕ → A →L[ℂ] P) (R : ℕ → A →L[ℂ] P) {C : ℝ}
    (hQ : HasEntryRectangularCap M N Q C)
    (hR : ∀ i, Tendsto (fun j => ofBoundedLinearMap M (Q i j)) l (𝓝 (ofBoundedLinearMap M (R i)))) :
    HasDistinctColumnBound M N R C := by
  intro n r hr x
  rw [norm_finOne_column, norm_finOne_column]
  exact norm_rectangle_limit_columns (nat_tail_filter_free hl)
    (fun (i : Fin n) (_ : Fin 1) k => ofBoundedLinearMap M (Q (r i) k) (x i))
    (fun (i : Fin n) (_ : Fin 1) => ofBoundedLinearMap M (R (r i)) (x i))
    (fun i _ => tendsto_pi_nhds.mp (hR (r i)) (x i)) _
    (fun c hc => hQ n 1 r c hr hc (fun i _ => x i))

/-- Actual ultraweak normality after both signed extraction stages, using the
full signed rectangle cap but no assumption of uniform normality in the
input family. The matrix effect-floor transfer is a separate theorem. -/
theorem exists_normal_rectangularly_bounded_iterated_entry_limits
    (Q : ℕ → ℕ → A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hQ : HasEntryRectangularCap M N Q C)
    (hN : ∀ i j, IsUltraweaklyContinuous M N (Q i j)) :
    ∃ (u : Ultrafilter ℕ) (R : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P),
      (u : Filter ℕ) ≤ atTop ∧
      RectangularBound (N := N) C (ofBoundedLinearMap M T) ∧
      (∀ i, IsUltraweaklyContinuous M N (R i)) ∧ IsUltraweaklyContinuous M N T ∧
      (∀ i, Tendsto (fun j => ofBoundedLinearMap M (Q i j)) (u : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M (R i)))) ∧
      Tendsto (fun i => ofBoundedLinearMap M (R i)) (u : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M T)) := by
  obtain ⟨u, R, T, hu, hRcap, hTcap, hR, hT⟩ :=
    exists_rectangularly_bounded_iterated_entry_limits M N Q hC hQ
  have hRn (i : ℕ) : IsUltraweaklyContinuous M N (R i) :=
    normal_of_entry_cluster M N (Q i) (R i) hC
      (entry_opNorm_le_of_rowBound M N Q hC hQ i) (hN i)
      (Or.inl (rowBound_of_entryRectangularCap M N Q hQ i)) (hR i)
  have hTn : IsUltraweaklyContinuous M N T :=
    normal_of_entry_cluster M N R T hC hRcap hRn
      (Or.inr (columnBound_of_first_entry_limit M N hu Q R hQ hR)) hT
  exact ⟨u, R, T, hu, hTcap, hRn, hTn, hR, hT⟩

end FromSignedBudget


end ExpectationGap.DistinctEntryNormality
