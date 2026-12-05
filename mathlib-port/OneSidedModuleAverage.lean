import ColumnRectangularBound
import CentralSupportSOT
import CentralOrbitBridge
import LocalizedRightModularity

/-! A common pointwise weak-operator cluster point of finite normalized right
column averages is right modular, simultaneously in all coordinates. -/

open Set Filter ContinuousLinearMap
open scoped Topology Matrix BigOperators CStarAlgebra

namespace ExpectationGap.OneSidedModuleAverage
open ColumnOrbit ColumnRectangularBound PointwiseWOT CentralOrbitBridge CentralSupport
  LocalizedColumnBound LocalizedRightModularity ColumnAveraging ColumnResidualWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

local notation "P" => M.toStarSubalgebra
local notation "Op" => H →L[ℂ] H
local notation "ρ" => M.toStarSubalgebra.subtype
local notation "PW" => P → (H →WOT[ℂ] H)
local notation "idStar" => (StarAlgHom.id ℂ P)

omit [CompleteSpace H] in
private theorem diag_agree {n : Type*} [Fintype n] [DecidableEq n] (p : Op) :
    hilbertDiagonal (J := n) p = diagonalOp n p := by
  ext x i
  rw [hilbertDiagonal_apply, diagonalOp_apply]

private theorem represented_eq_block {m n : Type} [Fintype n] (X : Matrix m n P) :
    represented ρ X = blockOperator M X := rfl

private theorem represented_mul_diag {m n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix m n P) (p : P) :
    represented ρ (X * scalarDiagonal n p) =
      (blockOperator M X).comp (diagonalOp n (ρ p)) := by
  rw [represented_mul, represented_scalarDiagonal, diag_agree, represented_eq_block]

private theorem observable_eq {R : P →L[ℂ] P} {p : P} (d : RectTest P) :
    observable (ρ p) d (liftMap ρ R) =
      letI := d.rowFinite
      letI := d.colFinite
      ‖(blockOperator M (d.matrix.map R)).comp (diagonalOp d.cols (ρ p))‖ := by
  rw [observable_liftMap]
  let : _ := d.rowFinite
  let : _ := d.colFinite
  let : _ := Classical.decEq d.cols
  exact congrArg norm (represented_mul_diag M (d.matrix.map R) p)

omit [CompleteSpace H] in
private theorem norm_zero_of_empty_columns {n : Type*} [Fintype n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : PiLp 2 (fun _ : n => H) →L[ℂ] E) (hn : ¬Nonempty n) : ‖T‖ = 0 := by
  have hT : T = 0 := by
    ext x
    have h : x = 0 := (WithLp.ext_iff 2).mpr (funext fun j => (hn ⟨j⟩).elim)
    simp [h]
  rw [hT]
  exact ContinuousLinearMap.opNorm_zero

private theorem block_zero (R : P →L[ℂ] P) :
    blockOperator M (fun _ _ : Unit => R 0) = 0 := by
  ext x i
  simp [blockOperator, RectangularObservation.rectangle_apply]

private theorem unit_zero_input :
    ‖represented ρ (fun _ _ : Unit => (0 : P))‖ ≤ 1 := by
  change ‖blockOperator M (fun _ _ : Unit => (0 : P →L[ℂ] P) 0)‖ ≤ 1
  rw [block_zero]
  exact ContinuousLinearMap.opNorm_zero.le.trans (zero_le_one : (0 : ℝ) ≤ 1)

private theorem zero_test_index : Nonempty (TestIndex ρ) :=
  ⟨⟨⟨Unit, Unit, inferInstance, inferInstance, fun _ _ => 0⟩, unit_zero_input M⟩⟩

private theorem zero_mem_full (R : P →L[ℂ] P) (p : P) :
    0 ∈ FullTestValues M R p := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, fun _ _ => 0,
    unit_zero_input M, ?_⟩
  rw [block_zero, zero_comp, norm_zero]

private theorem zero_mem_cut (R : P →L[ℂ] P) (p : P) :
    0 ∈ CutTestValues M R p := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, fun _ _ => 0,
    unit_zero_input M, ?_⟩
  simp only [zero_mul, block_zero, zero_comp, norm_zero]

private theorem localized_range_eq_full (R : P →L[ℂ] P) (p : P) :
    Set.range (fun d : TestIndex ρ => observable (ρ p) d.val (liftMap ρ R)) =
      FullTestValues M R p := by
  classical
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    let e := d.val
    let : _ := e.rowFinite
    let : _ := e.colFinite
    by_cases hn : Nonempty e.cols
    · exact ⟨e.rows, e.cols, e.rowFinite, e.colFinite, hn, e.matrix, d.property, observable_eq M e⟩
    · change observable (ρ p) e (liftMap ρ R) ∈ _
      rw [observable_eq, norm_zero_of_empty_columns _ hn]
      exact zero_mem_full M R p
  · rintro ⟨m, n, hm, hn, _, X, hX, rfl⟩
    let : _ := hm
    let : _ := hn
    let e : RectTest P := ⟨m, n, hm, hn, X⟩
    exact ⟨⟨e, hX⟩, observable_eq M e⟩


set_option maxHeartbeats 700000 in
private theorem block_norm_cap {C : ℝ} {R : P →L[ℂ] P}
    (hR : ColumnOrbit.RectangularBound (N := M) C (liftMap ρ R))
    (m n : Type) [Fintype m] [Fintype n] (X : Matrix m n P) :
    ‖represented ρ (X.map R)‖ ≤ C * ‖represented ρ X‖ :=
  rectangularBound_of_finite hR X

private theorem cut_subset_full (R : P →L[ℂ] P) (p : P) (hp : IsStarProjection p) :
    CutTestValues M R p ⊆ FullTestValues M R p := by
  classical
  rintro _ ⟨m, n, hm, hn, hne, X, hX, rfl⟩
  let : _ := hm
  let : _ := hn
  let Y := rightCut M X p
  have hdiag : ‖diagonalOp n (ρ p)‖ ≤ 1 :=
    IsStarProjection.norm_le _ (isStarProjection_diagonalOp (hp.map ρ))
  have hY : ‖blockOperator M Y‖ ≤ 1 := by
    rw [blockOperator_rightCut]
    refine (opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hX hdiag (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ⟨m, n, hm, hn, hne, Y, hY, rfl⟩

private theorem cut_test_le_sSup (R : P →L[ℂ] P) (p : P)
    (hG : BddAbove (CutTestValues M R p)) (m n : Type) [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n P) (hX : ‖represented ρ X‖ ≤ 1) :
    ‖represented ρ (((X * scalarDiagonal n p).map R) * scalarDiagonal n p)‖ ≤
      sSup (CutTestValues M R p) := by
  rw [represented_mul_diag]
  by_cases hn : Nonempty n
  · apply le_csSup hG
    refine ⟨m, n, inferInstance, inferInstance, hn, X, hX, ?_⟩
    have h : X * scalarDiagonal n p = rightCut M X p := by
      ext i j
      simp [scalarDiagonal, rightCut, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [h]
    rfl
  · rw [norm_zero_of_empty_columns _ hn]
    exact le_csSup hG (zero_mem_cut M R p)

private theorem full_le_of_support (R : P →L[ℂ] P) (p z : P)
    (hp : IsStarProjection p) (hzp : z * p = p)
    (hbz : BddAbove (FullTestValues M R z)) :
    sSup (FullTestValues M R p) ≤ sSup (FullTestValues M R z) := by
  apply csSup_le ⟨0, zero_mem_full M R p⟩
  rintro _ ⟨m, n, hm, hn, hne, X, hX, rfl⟩
  let : _ := hm
  let : _ := hn
  let B := blockOperator M (X.map R)
  let Dp := diagonalOp n (ρ p)
  let Dz := diagonalOp n (ρ z)
  have hD : Dz * Dp = Dp := by
    dsimp [Dz, Dp]
    rw [diagonalOp_mul]
    change diagonalOp n (ρ z * ρ p) = diagonalOp n (ρ p)
    simpa only [map_mul] using congrArg (fun y : P => diagonalOp n (ρ y)) hzp
  have hDp : ‖Dp‖ ≤ 1 :=
    IsStarProjection.norm_le _ (isStarProjection_diagonalOp (hp.map ρ))
  change ‖B.comp Dp‖ ≤ _
  have he : B.comp Dp = (B.comp Dz).comp Dp := by
    change B.comp Dp = B.comp (Dz * Dp)
    rw [hD]
  rw [he]
  refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hDp (norm_nonneg _)).trans ?_)
  rw [mul_one]
  exact le_csSup hbz ⟨m, n, hm, hn, hne, X, hX, rfl⟩

private theorem step_liftMap (R : P →L[ℂ] P) (a : RightColumn P) :
    step (N := M) (M := M) idStar a (liftMap ρ R) = liftMap ρ (entryAverage R a.entry) := by
  funext x
  apply ContinuousLinearMapWOT.toCLM_injective
  rw [step_toCLM_apply]
  change (∑ i, ρ (R (x * star (a.entry i))) * ρ (a.entry i)) =
    ρ (∑ i, R (x * star (a.entry i)) * a.entry i)
  simp only [map_sum, map_mul]

private noncomputable def carrierIn (p : P) : P := ⟨carrier M (ρ p), (carrier_mem_central M p.property).1⟩

private theorem carrierIn_projection (p : P) : IsStarProjection (carrierIn M p) := by
  have h := carrier_projection M (ρ p)
  exact ⟨Subtype.ext h.1.eq, Subtype.ext h.2.star_eq⟩

private theorem carrierIn_mul (p : P) : carrierIn M p * p = p :=
  Subtype.ext (carrier_mul_original M (ρ p))

private theorem carrierIn_central (p a : P) : a * carrierIn M p = carrierIn M p * a := by
  apply Subtype.ext
  exact (VonNeumannAlgebra.mem_commutant_iff.mp
    (carrier_mem_central M p.property).2 (ρ a) a.property)


private noncomputable def prefixEntry {U : Set Op}
    (hU : ∀ u ∈ U, u ∈ M) (F : Finset U) (i : Fin (Fintype.card (↥F))) : P :=
  let u : F := (Fintype.equivFin (↥F)).symm i
  ⟨u.val.val, hU u.val.val u.val.property⟩

private theorem initialSum_prefixEntry {U : Set Op} (hU : ∀ u ∈ U, u ∈ M) (F : Finset U) :
    ρ (initialSum (prefixEntry M hU F)) = finiteSupport U F := by
  classical
  unfold initialSum finiteSupport
  rw [map_sum]
  let g : U → Op := fun u => star u.val * u.val
  change (∑ i, g ((Fintype.equivFin (↥F)).symm i).val) = ∑ u ∈ F, g u
  rw [Equiv.sum_comp (Fintype.equivFin (↥F)).symm (fun u => g u.val), Finset.sum_coe_sort]

private theorem prefixEntry_initial_projection {U : Set Op} (hU : ∀ u ∈ U, u ∈ M)
    (hcube : ∀ u ∈ U, u * star u * u = u)
    (horth : U.Pairwise fun u v => (star u * u) * (star v * v) = 0) (F : Finset U) :
    IsStarProjection (initialSum (prefixEntry M hU F)) := by
  have h : IsStarProjection (ρ (initialSum (prefixEntry M hU F))) := by
    rw [initialSum_prefixEntry]
    exact finiteSupport_projection hcube horth F
  exact ⟨Subtype.ext h.1.eq, Subtype.ext h.2.star_eq⟩

private theorem residual_prefix_tendsto {U : Set Op} (hU : ∀ u ∈ U, u ∈ M)
    (hcube : ∀ u ∈ U, u * star u * u = u)
    (horth : U.Pairwise fun u v => (star u * u) * (star v * v) = 0) (p : P)
    (hcov : coverProjection U = carrier M (ρ p))
    (n : Type) [Fintype n] [DecidableEq n] (x : PiLp 2 fun _ : n => H) :
    Tendsto (fun F : Finset U =>
      hilbertDiagonal (ρ (residual (prefixEntry M hU F) * carrierIn M p)) x) atTop (𝓝 0) := by
  have he (F : Finset U) :
      ρ (residual (prefixEntry M hU F) * carrierIn M p) =
        (1 - finiteSupport U F) * carrier M (ρ p) := by
    simp only [ColumnAveraging.residual, map_mul, map_sub, map_one, initialSum_prefixEntry]
    rfl
  simp only [he]
  exact tendsto_hilbertDiagonal_apply_zero _ (fun y =>
    finiteResidual_tendsto_zero hcube horth (carrier_projection M (ρ p)) hcov y) x

set_option maxHeartbeats 1200000 in
private theorem localizedSup_forward {τ : Type*} {K : Set (τ → PW)}
    (hKc : IsCompact K)
    (hK : MinimalOrbit.IsMinimalInvariant (familyStep (N := M) (M := M) idStar) K)
    (C : ℝ) (hC : 0 ≤ C) (t : τ)
    (hball : ∀ θ ∈ K, θ t ∈ rectangularBall M M C)
    {θ : τ → PW} (hθ : θ ∈ K)
    (R : P →L[ℂ] P) (hR : liftMap ρ R = θ t)
    (p : P) (hp : IsStarProjection p) :
    localizedSup ρ (ρ (carrierIn M p)) (θ t) ≤ sSup (CutTestValues M R p) := by
  classical
  have : Nonempty (TestIndex ρ) := zero_test_index M
  let z := carrierIn M p
  have hz : IsStarProjection z := carrierIn_projection M p
  obtain ⟨U, hU, horth, hcov⟩ := exists_cover M p.property (hp.map ρ)
  let hm : ∀ u ∈ U, u ∈ M := fun u hu => (hU u hu).1
  let hcube : ∀ u ∈ U, u * star u * u = u := fun u hu => (hU u hu).2.2.1
  let κ : Finset U → Type := fun F => Fin (Fintype.card (↥F))
  let v : ∀ F, κ F → P := prefixEntry M hm
  have hs (F : Finset U) : IsStarProjection (initialSum (v F)) :=
    prefixEntry_initial_projection M hm hcube horth F
  let choose : Finset U → RightColumn P := fun F =>
    ⟨κ F ⊕ Unit, inferInstance, residualColumn (v F), residualColumn_normalized (hs F)⟩
  have havail (η : τ → PW) (hη : η ∈ K) :
      ∃ S : P →L[ℂ] P, liftMap ρ S = η t :=
    let ⟨S, _, hS⟩ := (mem_pointwiseBall_iff hC).mp (hball η hη).1
    ⟨S, hS⟩
  have hbdd (η : τ → PW) (hη : η ∈ K) :
      BddAbove (Set.range fun i : TestIndex ρ => observable (ρ z) i.val (η t)) := by
    obtain ⟨S, hS⟩ := havail η hη
    rw [← hS, localized_range_eq_full]
    refine fullTestValues_bddAbove_of_rectangular_bound M S hC ?_ hz
    have h := (hball η hη).2
    rw [← hS] at h
    exact block_norm_cap M h
  have hdec (a : RightColumn P) (η : τ → PW) (hη : η ∈ K) :
      localizedSup ρ (ρ z) (familyStep idStar a η t) ≤ localizedSup ρ (ρ z) (η t) := by
    obtain ⟨S, hS⟩ := havail η hη
    change localizedSup ρ (ρ z) (step idStar a (η t)) ≤ _
    rw [← hS, step_liftMap]
    have hnorm : IsStarProjection (initialSum a.entry) := by
      rw [initialSum, a.normalized]
      exact IsStarProjection.one P
    refine centralSup_decreases_under_average ρ S a.entry z
      (fun i => carrierIn_central M p (a.entry i)) hnorm ?_
    rw [hS]
    exact hbdd η hη
  have hRcap : ColumnOrbit.RectangularBound (N := M) C (liftMap ρ R) := hR ▸ (hball θ hθ).2
  have hbG : BddAbove (CutTestValues M R p) :=
    (fullTestValues_bddAbove_of_rectangular_bound M R hC (block_norm_cap M hRcap) hp).mono
      (cut_subset_full M R p hp)
  have hvp (F : Finset U) (i : κ F) : p * v F i = v F i := by
    apply Subtype.ext
    let u : F := (Fintype.equivFin (↥F)).symm i
    exact (hU u.val.val u.val.property).2.2.2.1
  have hvz (F : Finset U) (i : κ F) : v F i * z = v F i := by
    apply Subtype.ext
    let u : F := (Fintype.equivFin (↥F)).symm i
    exact (hU u.val.val u.val.property).2.2.2.2
  refine localizedSup_le_of_prefixes (l := atTop) hKc hK choose
    (fun η => η t) (continuous_apply t) ρ R p z hp v hvp hvz hs hbdd hdec hθ
    (fun F => ?_) hC (block_norm_cap M hRcap)
    (fun m n _ _ _ F Y hY => cut_test_le_sSup M R p hbG m (κ F × n) Y hY)
    (residual_prefix_tendsto M hm hcube horth p hcov)
  change step idStar (choose F) (θ t) = _
  rw [← hR, step_liftMap]


set_option maxHeartbeats 1000000 in
private theorem right_module_at_orbit {τ : Type*} {K : Set (τ → PW)}
    (hKc : IsCompact K)
    (hK : MinimalOrbit.IsMinimalInvariant (familyStep (N := M) (M := M) idStar) K)
    (C : ℝ) (hC : 0 ≤ C) (t : τ)
    (hball : ∀ θ ∈ K, θ t ∈ rectangularBall M M C)
    {θ : τ → PW} (hθ : θ ∈ K)
    (R : P →L[ℂ] P) (hR : liftMap ρ R = θ t) :
    ∀ x y : P, R (x * y) = R x * y := by
  have hr : RectangularBound (N := M) C (liftMap ρ R) := hR ▸ (hball θ hθ).2
  have hcap := block_norm_cap M hr
  apply right_module_of_rectangular_bound_and_localized_sup_eq M R hC hcap
  intro p hp
  let z := carrierIn M p
  have hz : IsStarProjection z := carrierIn_projection M p
  have hbP := fullTestValues_bddAbove_of_rectangular_bound M R hC hcap hp
  have hbZ := fullTestValues_bddAbove_of_rectangular_bound M R hC hcap hz
  apply le_antisymm
  · refine (full_le_of_support M R p z hp (carrierIn_mul M p) hbZ).trans ?_
    have h := localizedSup_forward M hKc hK C hC t hball hθ R hR p hp
    rw [← hR] at h
    simpa only [localizedSup, iSup, localized_range_eq_full] using h
  · exact csSup_le_csSup hbP ⟨0, zero_mem_cut M R p⟩ (cut_subset_full M R p hp)

private theorem closure_familyOrbit_subset_ball {τ : Type*} (C : τ → ℝ) (f : τ → PW)
    (hf : ∀ t, f t ∈ rectangularBall M M (C t)) :
    closure (familyOrbit (N := M) (M := M) idStar f) ⊆
      {g : τ → PW | ∀ t, g t ∈ rectangularBall M M (C t)} := by
  apply closure_minimal _ (isCompact_family_rectangularBall M M C).isClosed
  rintro _ ⟨a, rfl⟩ t
  exact step_mem_rectangularBall idStar a (hf t)
    (preservesRectangularBound idStar a (C t) (f t) (hf t))

set_option maxHeartbeats 1000000 in
/-- Any simultaneous family of maps satisfying finite rectangular norm
bounds admits right-module maps in the common column orbit closure.
The approximating column is shared by the entire family. -/
theorem exists_rightModule_in_common_column_closure {τ : Type*} (C : τ → ℝ)
    (hC : ∀ t, 0 ≤ C t) (S : τ → P →L[ℂ] P)
    (hcb : ∀ t, RectangularBound (N := M) (C t) (liftMap ρ (S t))) :
    ∃ R : τ → P →L[ℂ] P,
      (fun t => liftMap ρ (R t)) ∈
        closure (familyOrbit (N := M) (M := M) idStar (fun t => liftMap ρ (S t))) ∧
      (∀ t, RectangularBound (N := M) (C t) (liftMap ρ (R t))) ∧
      (∀ t x y, R t (x * y) = R t x * y) := by
  classical
  let f : τ → PW := fun t => liftMap ρ (S t)
  have hf (t : τ) : f t ∈ rectangularBall M M (C t) :=
    ⟨(mem_pointwiseBall_iff (hC t)).mpr
      ⟨S t, (S t).opNorm_le_bound (hC t) (fun x => (hcb t).pointwise x), rfl⟩, hcb t⟩
  obtain ⟨K, hKcl, hKc, hK⟩ := exists_minimal_familyOrbit idStar C f hf
  obtain ⟨θ, hθ⟩ := hK.nonempty
  have hball (η : τ → PW) (hη : η ∈ K) (t : τ) : η t ∈ rectangularBall M M (C t) :=
    closure_familyOrbit_subset_ball M C f hf (hKcl hη) t
  have hall (t : τ) : ∃ R : P →L[ℂ] P, liftMap ρ R = θ t := by
    obtain ⟨T, _, hT⟩ := (mem_pointwiseBall_iff (hC t)).mp (hball θ hθ t).1
    exact ⟨T, hT⟩
  choose R hR using hall
  refine ⟨R, ?_, ?_, fun t => right_module_at_orbit M hKc hK (C t) (hC t) t
    (fun η hη => hball η hη t) hθ (R t) (hR t)⟩
  · change (fun t => liftMap ρ (R t)) ∈ closure (familyOrbit idStar f)
    rw [funext hR]
    exact hKcl hθ
  · intro t
    rw [hR]
    exact (hball θ hθ t).2

/-- The closure statement also gives one genuine filter of normalized
columns, shared by every map and every operator test. -/
theorem exists_rightModule_common_column_filter {τ : Type*} (C : τ → ℝ)
    (hC : ∀ t, 0 ≤ C t) (S : τ → P →L[ℂ] P)
    (hcb : ∀ t, RectangularBound (N := M) (C t) (liftMap ρ (S t))) :
    ∃ (R : τ → P →L[ℂ] P) (l : Filter (RightColumn P)), NeBot l ∧
      Tendsto (fun a => familyStep (N := M) (M := M) idStar a (fun t => liftMap ρ (S t)))
        l (𝓝 (fun t => liftMap ρ (R t))) ∧
      (∀ t, RectangularBound (N := M) (C t) (liftMap ρ (R t))) ∧
      (∀ t x y, R t (x * y) = R t x * y) := by
  obtain ⟨R, hR, hb, hmod⟩ := exists_rightModule_in_common_column_closure M C hC S hcb
  let orbit : RightColumn P → τ → PW := fun a => familyStep idStar a (fun t => liftMap ρ (S t))
  let l := comap orbit (𝓝 (fun t => liftMap ρ (R t)))
  have hl : NeBot l := by
    apply comap_neBot_iff.mpr
    intro U hU
    obtain ⟨g, hgU, hg⟩ := mem_closure_iff_nhds.mp hR U hU
    obtain ⟨a, rfl⟩ := hg
    exact ⟨a, hgU⟩
  exact ⟨R, l, hl, tendsto_comap, hb, hmod⟩

end ExpectationGap.OneSidedModuleAverage
