import DistinctExtractionWindows
import ColumnOrbitCompactness

/-! Common free-ultrafilter limits of the signed entry array and preservation
of all finite rectangular norm budgets. No positivity or normality of the
limit is concluded in this module. -/

open Set Filter
open scoped Topology Matrix

namespace ExpectationGap.CommonExtractionLimits
open DistinctExtractionWindows PointwiseWOT RectangularObservation

/-- Independent choices from a free filter can approximate any finite
tuple of limits with pairwise distinct input indices. -/
theorem mem_closure_injective_tuples {X I : Type*} [Fintype I] {B : I → Type*}
    [∀ i, TopologicalSpace (B i)] (L : Filter X) [NeBot L]
    (hfree : ∀ a, ∀ᶠ b in L, a ≠ b) (v : ∀ i, X → B i) (b : ∀ i, B i)
    (hlim : ∀ i, Tendsto (v i) L (𝓝 (b i))) :
    b ∈ closure {z | ∃ a : I → X, Function.Injective a ∧ z = fun i => v i (a i)} := by
  classical
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi] at hU
  obtain ⟨I', _, t, ht, hU'⟩ := Filter.mem_pi.mp hU
  let P (a : X) := ∀ i, v i a ∈ t i
  have hp : ∀ᶠ a in L, P a :=
    Filter.eventually_all.2 fun i => (hlim i).eventually (ht i)
  obtain ⟨f, hf⟩ := Candidate2Triangular.selectOfEventually L hp (fun a _ => hfree a) (Fintype.card I)
  let a := f ∘ Fintype.equivFin I
  have ha : Function.Injective a :=
    (Candidate2Triangular.injective_of_good_neq (R := fun _ _ => True)
      ⟨hf.1, fun i j hij => ⟨hf.2 i j hij, trivial⟩⟩).comp (Fintype.equivFin I).injective
  exact ⟨fun i => v i (a i), hU' (fun i _ => hf.1 _ i), a, ha, rfl⟩

section CompactLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "PW" => A → (H →WOT[ℂ] H)

/-- A single ultrafilter can be fixed before taking both rounds of pointwise
WOT limits; no change of filter is used in passing to the second round. -/
theorem exists_common_iterated_wot_limits
    (Q : ℕ → ℕ → A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C) (hQ : ∀ i j, ‖Q i j‖ ≤ C) :
    ∃ (u : Ultrafilter ℕ) (R : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P),
      (u : Filter ℕ) ≤ atTop ∧ (∀ i, ‖R i‖ ≤ C) ∧ ‖T‖ ≤ C ∧
      (∀ i, Tendsto (fun j => ofBoundedLinearMap M (Q i j)) (u : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M (R i)))) ∧
      Tendsto (fun i => ofBoundedLinearMap M (R i)) (u : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M T)) := by
  classical
  obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  have oneLimit (S : ℕ → A →L[ℂ] P) (hS : ∀ i, ‖S i‖ ≤ C) :
      ∃ T : A →L[ℂ] P, ‖T‖ ≤ C ∧ Tendsto (fun i => ofBoundedLinearMap M (S i))
        (u : Filter ℕ) (𝓝 (ofBoundedLinearMap M T)) := by
    let f : ℕ → PW := fun i => ofBoundedLinearMap M (S i)
    have hf : ∀ i, f i ∈ pointwiseBall M C := fun i =>
      (mem_pointwiseBall_iff hC).mpr ⟨S i, hS i, rfl⟩
    have hmem : (↑(u.map f) : Filter PW) ≤ 𝓟 (pointwiseBall M C) := by
      change Filter.map f (u : Filter ℕ) ≤ 𝓟 _
      exact Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hf))
    have hcompact : IsCompact (pointwiseBall M C : Set PW) := isCompact_pointwiseBall M C
    obtain ⟨g, hg, hlim⟩ := hcompact.ultrafilter_le_nhds _ hmem
    obtain ⟨T, hb, hT⟩ := (mem_pointwiseBall_iff hC).mp hg
    rw [← hT] at hlim
    exact ⟨T, hb, hlim⟩
  have hfirst (i : ℕ) := oneLimit (Q i) (hQ i)
  choose R hR hRT using hfirst
  obtain ⟨T, hT, hTT⟩ := oneLimit R hR
  exact ⟨u, R, T, hu, hR, hT, hRT, hTT⟩

end CompactLimits


section RectangularLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m n ι : Type*} [Fintype m] [Fintype n]
local notation "OW" => H →WOT[ℂ] H

/-- A genuine rectangular norm estimate passes to the limit when the
columns may be sampled at independent, distinct indices. -/
theorem norm_rectangle_limit_columns {l : Filter ι} [NeBot l]
    (hfree : ∀ a, ∀ᶠ b in l, a ≠ b) (v : m → n → ι → OW) (T : m → n → OW)
    (hT : ∀ i j, Tendsto (v i j) l (𝓝 (T i j))) (C : ℝ)
    (hC : ∀ a : n → ι, Function.Injective a →
      ‖(rectangleWOT fun i j => v i j (a j)).toCLM‖ ≤ C) :
    ‖(rectangleWOT T).toCLM‖ ≤ C := by
  let f (j : n) (a : ι) (i : m) := v i j a
  let t (j : n) (i : m) := T i j
  have hf (j : n) : Tendsto (f j) l (𝓝 (t j)) := tendsto_pi_nhds.mpr fun i => hT i j
  have hc := mem_closure_injective_tuples l hfree f t hf
  let R (s : n → m → OW) := rectangleWOT fun i j => s j i
  have hR : Continuous R :=
    continuous_rectangleWOT.comp (continuous_pi fun i => continuous_pi fun j => continuous_apply_apply j i)
  let B := {s : n → m → OW | ‖(R s).toCLM‖ ≤ C}
  have hb : IsClosed B := (isClosed_opNorm_le C).preimage hR
  have hs : {z | ∃ a : n → ι, Function.Injective a ∧ z = fun j => f j (a j)} ⊆ B := by
    rintro _ ⟨a, ha, rfl⟩
    exact hC a ha
  exact (closure_minimal hs hb) hc

/-- Rowwise variant of the distinct rectangular limit estimate. -/
theorem norm_rectangle_limit_rows {l : Filter ι} [NeBot l]
    (hfree : ∀ a, ∀ᶠ b in l, a ≠ b) (v : m → n → ι → OW) (T : m → n → OW)
    (hT : ∀ i j, Tendsto (v i j) l (𝓝 (T i j))) (C : ℝ)
    (hC : ∀ a : m → ι, Function.Injective a →
      ‖(rectangleWOT fun i j => v i j (a i)).toCLM‖ ≤ C) :
    ‖(rectangleWOT T).toCLM‖ ≤ C := by
  let f (i : m) (a : ι) (j : n) := v i j a
  let t (i : m) (j : n) := T i j
  have hf (i : m) : Tendsto (f i) l (𝓝 (t i)) := tendsto_pi_nhds.mpr fun j => hT i j
  have hc := mem_closure_injective_tuples l hfree f t hf
  let R (s : m → n → OW) := rectangleWOT s
  have hR : Continuous R := continuous_rectangleWOT
  let B := {s : m → n → OW | ‖(R s).toCLM‖ ≤ C}
  have hb : IsClosed B := (isClosed_opNorm_le C).preimage hR
  have hs : {z | ∃ a : m → ι, Function.Injective a ∧ z = fun i => f i (a i)} ⊆ B := by
    rintro _ ⟨a, ha, rfl⟩
    exact hC a ha
  exact (closure_minimal hs hb) hc

end RectangularLimits

section IteratedRectangularCap

open ColumnOrbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H

/-- Signed norm control of matrices whose rows and columns are sampled at
distinct indices independently. -/
def HasEntryRectangularCap (Q : ℕ → ℕ → A →L[ℂ] P) (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ), Function.Injective r → Function.Injective c →
    ∀ X : Matrix (Fin m) (Fin n) A,
      ‖rectangle (fun i j => (Q (r i) (c j) (X i j) : Op))‖ ≤
        C * ‖rectangle (fun i j => (X i j : Op))‖

/-- The signed estimate survives both stages on the same common free filter.
This independently supplies the rectangular cap, before any phase argument. -/
theorem rectangularBound_of_iterated_entry_limits
    {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (Q : ℕ → ℕ → A →L[ℂ] P) (R : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P) (C : ℝ)
    (hQ : HasEntryRectangularCap M N Q C)
    (hR : ∀ i, Tendsto (fun j => ofBoundedLinearMap M (Q i j)) l (𝓝 (ofBoundedLinearMap M (R i))))
    (hT : Tendsto (fun i => ofBoundedLinearMap M (R i)) l (𝓝 (ofBoundedLinearMap M T))) :
    RectangularBound (N := N) C (ofBoundedLinearMap M T) := by
  intro m n X
  let K : ℝ := C * ‖rectangle (fun i j => (X i j : Op))‖
  have hc (r : Fin m → ℕ) (hr : Function.Injective r) :
      ‖rectangle (fun i j => (R (r i) (X i j) : Op))‖ ≤ K := by
    exact norm_rectangle_limit_columns (nat_tail_filter_free hl)
      (fun i j k => ofBoundedLinearMap M (Q (r i) k) (X i j))
      (fun i j => ofBoundedLinearMap M (R (r i)) (X i j))
      (fun i j => tendsto_pi_nhds.mp (hR (r i)) (X i j)) K
      (fun c hj => hQ m n r c hr hj X)
  exact norm_rectangle_limit_rows (nat_tail_filter_free hl)
    (fun i j k => ofBoundedLinearMap M (R k) (X i j))
    (fun i j => ofBoundedLinearMap M T (X i j))
    (fun i j => tendsto_pi_nhds.mp hT (X i j)) K hc

end IteratedRectangularCap


section FromRectangularBudget

open ColumnOrbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H

omit [CompleteSpace H] in
private theorem norm_singleton_rectangle (U : Op) : ‖rectangle (fun _ _ : Fin 1 => U)‖ = ‖U‖ := by
  have hn (u : PiLp 2 fun _ : Fin 1 => H) : ‖u‖ = ‖u (0 : Fin 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  let B := rectangle (fun _ _ : Fin 1 => U)
  have he (u : PiLp 2 fun _ : Fin 1 => H) : B u (0 : Fin 1) = U (u (0 : Fin 1)) := by
    simp [B]
  apply le_antisymm
  · refine B.opNorm_le_bound (norm_nonneg _) fun u => ?_
    rw [hn (B u), he, hn u]
    exact U.le_opNorm _
  · refine U.opNorm_le_bound (norm_nonneg B) fun x => ?_
    let u : PiLp 2 fun _ : Fin 1 => H := WithLp.toLp 2 (fun _ => x)
    simpa only [hn (B u), he, hn u] using B.le_opNorm u

private theorem norm_entry_le_of_rectangularCap (Q : ℕ → ℕ → A →L[ℂ] P) {C : ℝ}
    (hC : 0 ≤ C) (hQ : HasEntryRectangularCap M N Q C) (i j : ℕ) : ‖Q i j‖ ≤ C := by
  apply (Q i j).opNorm_le_bound hC
  intro x
  have h := hQ 1 1 (fun _ => i) (fun _ => j)
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b) (fun _ _ => x)
  change ‖((Q i j) x : Op)‖ ≤ C * ‖(x : Op)‖
  simpa only [norm_singleton_rectangle] using h

/-- From the signed budget alone, extract iterated limits along one free
ultrafilter and a genuine finite rectangular cap on the final map.
This statement deliberately does not assert normality or a floor. -/
theorem exists_rectangularly_bounded_iterated_entry_limits
    (Q : ℕ → ℕ → A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C) (hQ : HasEntryRectangularCap M N Q C) :
    ∃ (u : Ultrafilter ℕ) (R : ℕ → A →L[ℂ] P) (T : A →L[ℂ] P),
      (u : Filter ℕ) ≤ atTop ∧ (∀ i, ‖R i‖ ≤ C) ∧
      RectangularBound (N := N) C (ofBoundedLinearMap M T) ∧
      (∀ i, Tendsto (fun j => ofBoundedLinearMap M (Q i j)) (u : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M (R i)))) ∧
      Tendsto (fun i => ofBoundedLinearMap M (R i)) (u : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M T)) := by
  obtain ⟨u, R, T, hu, hR, _, hRR, hTT⟩ :=
    exists_common_iterated_wot_limits M N Q hC (norm_entry_le_of_rectangularCap M N Q hC hQ)
  exact ⟨u, R, T, hu, hR, rectangularBound_of_iterated_entry_limits M N hu Q R T C hQ hRR hTT,
    hRR, hTT⟩

end FromRectangularBudget


end ExpectationGap.CommonExtractionLimits
