import LocalizedColumnBound
import MinimallyInvariantOrbit

/-! Joint WOT cluster selection and constancy of the central rectangular
observable on a minimal compact invariant orbit. -/

open Set Filter ContinuousLinearMap
open scoped Topology Matrix BigOperators CStarAlgebra

namespace ExpectationGap.CentralOrbitBridge

open ExpectationGap.ColumnAveraging ExpectationGap.ColumnResidualWOT
open ExpectationGap.RectangularObservation ExpectationGap.LocalizedColumnBound

/-- One ultrafilter refining the original directed net captures a single
joint limit in the compact set. In particular the refinement never depends
on which coordinate or rectangular test is subsequently evaluated. -/
theorem exists_joint_cluster {Ω T : Type*} [TopologicalSpace T] {l : Filter Ω} [NeBot l]
    {K : Set T} (hK : IsCompact K) (A : Ω → T) (hA : ∀ᶠ a in l, A a ∈ K) :
    ∃ q ∈ K, ∃ u : Ultrafilter Ω, (u : Filter Ω) ≤ l ∧ Tendsto A (u : Filter Ω) (𝓝 q) := by
  let u := Ultrafilter.of l
  have hu : (u : Filter Ω) ≤ l := Ultrafilter.of_le _
  have hmem : K ∈ Ultrafilter.map A u := Ultrafilter.mem_map.mpr (hu hA)
  obtain ⟨q, hq, ht⟩ := hK.ultrafilter_le_nhds' _ hmem
  exact ⟨q, hq, u, hu, ht⟩

variable {P H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A single localized rectangular observation of a map in pointwise WOT. -/
noncomputable def testOp {m n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix m n P) (z : H →L[ℂ] H) (φ : P → H →WOT[ℂ] H) :
    (PiLp 2 fun _ : n => H) →WOT[ℂ] (PiLp 2 fun _ : m => H) :=
  .ofCLM ((rectangleWOT (fun i j => φ (X i j))).toCLM.comp (hilbertDiagonal z))

theorem continuous_testOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n P) (z : H →L[ℂ] H) : Continuous (testOp X z) := by
  have he : Continuous (fun φ : P → H →WOT[ℂ] H => fun i j => φ (X i j)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (X i j)
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro u v
  exact ContinuousLinearMapWOT.continuous_inner_apply
    (continuous_rectangleWOT.comp he) (hilbertDiagonal z u) v

variable [CStarAlgebra P]

theorem testOp_of_represented {m n : Type*} [Fintype n] [DecidableEq n]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P) (X : Matrix m n P) (z : P) :
    testOp X (ρ z) (fun x => .ofCLM (ρ (S x))) =
      .ofCLM (represented ρ (X.map S * scalarDiagonal n z)) := by
  rw [represented_mul, represented_scalarDiagonal]
  rfl

/-- Index arbitrary rectangular contractions, at universe zero so the
catalog agrees with the finite matrix tests in the compact orbit. -/
structure RectTest (P : Type*) where
  rows : Type
  cols : Type
  rowFinite : Fintype rows
  colFinite : Fintype cols
  matrix : Matrix rows cols P

noncomputable def testInputNorm (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (d : RectTest P) : ℝ :=
  letI := d.rowFinite
  letI := d.colFinite
  ‖represented ρ d.matrix‖

abbrev TestIndex (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) := {d : RectTest P // testInputNorm ρ d ≤ 1}

noncomputable def observable (z : H →L[ℂ] H) (d : RectTest P) (φ : P → H →WOT[ℂ] H) : ℝ :=
  letI := d.rowFinite
  letI := d.colFinite
  letI := Classical.decEq d.cols
  ‖(testOp d.matrix z φ).toCLM‖

omit [CStarAlgebra P] in
theorem lowerSemicontinuous_observable (z : H →L[ℂ] H) (d : RectTest P) :
    LowerSemicontinuous (observable z d) := by
  let _ := d.rowFinite
  let _ := d.colFinite
  let _ := Classical.decEq d.cols
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  exact (isClosed_opNorm_le c).preimage (continuous_testOp d.matrix z)

/-- The genuine operator-norm supremum, defined on arbitrary coordinates
but used only on the pointwise bounded set in the constancy lemma. -/
noncomputable def localizedSup (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : H →L[ℂ] H)
    (φ : P → H →WOT[ℂ] H) : ℝ :=
  ⨆ i : TestIndex ρ, observable z i.val φ

theorem localizedSup_const_on_minimal {ι : Type*}
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : H →L[ℂ] H)
    {step : ι → (P → H →WOT[ℂ] H) → (P → H →WOT[ℂ] H)}
    {K : Set (P → H →WOT[ℂ] H)}
    (hK : ExpectationGap.MinimalOrbit.IsMinimalInvariant step K) [Nonempty (TestIndex ρ)]
    (hbdd : ∀ φ ∈ K, BddAbove (Set.range fun i : TestIndex ρ => observable z i.val φ))
    (hdec : ∀ i φ, φ ∈ K → localizedSup ρ z (step i φ) ≤ localizedSup ρ z φ)
    {φ ψ : P → H →WOT[ℂ] H} (hφ : φ ∈ K) (hψ : ψ ∈ K) :
    localizedSup ρ z φ = localizedSup ρ z ψ := by
  apply hK.observable_eq _ hdec hφ hψ
  rw [← lowerSemicontinuous_restrict_iff]
  exact lowerSemicontinuous_real_iSup
    (fun (i : TestIndex ρ) (x : K) => observable z i.val x.val)
    (fun i => (lowerSemicontinuous_iff_isClosed_preimage.mpr fun c =>
      ((lowerSemicontinuous_observable z i.val).isClosed_preimage c).preimage
        continuous_subtype_val))
    (fun x => hbdd _ x.property)

/-- Passing to a joint WOT cluster, then to every rectangular norm test.
The last equality uses one minimal-set observable, never independent
choices of a cluster at different test coordinates. -/
theorem localizedSup_le_of_joint_cluster {Ω T Act : Type*} [TopologicalSpace T]
    {l : Filter Ω} [NeBot l] {step : Act → T → T} {K : Set T}
    (hKc : IsCompact K) (hK : ExpectationGap.MinimalOrbit.IsMinimalInvariant step K)
    (choose : Ω → Act) (view : T → P → H →WOT[ℂ] H) (hview : Continuous view)
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : H →L[ℂ] H) [Nonempty (TestIndex ρ)]
    (hbdd : ∀ θ ∈ K, BddAbove (Set.range fun i : TestIndex ρ => observable z i.val (view θ)))
    (hdec : ∀ i θ, θ ∈ K → localizedSup ρ z (view (step i θ)) ≤ localizedSup ρ z (view θ))
    {θ : T} (hθ : θ ∈ K) {G : ℝ}
    (hforward : ∀ (q : T) (u : Ultrafilter Ω),
      (u : Filter Ω) ≤ l → Tendsto (fun a => step (choose a) θ) (u : Filter Ω) (𝓝 q) →
        ∀ i : TestIndex ρ, observable z i.val (view q) ≤ G) :
    localizedSup ρ z (view θ) ≤ G := by
  have hcont : LowerSemicontinuousOn (fun x => localizedSup ρ z (view x)) K := by
    rw [← lowerSemicontinuous_restrict_iff]
    refine lowerSemicontinuous_real_iSup
      (fun (i : TestIndex ρ) (x : K) => observable z i.val (view x.val)) ?_ (fun x => hbdd _ x.property)
    intro i
    exact lowerSemicontinuous_iff_isClosed_preimage.mpr fun c =>
      ((lowerSemicontinuous_observable z i.val).isClosed_preimage c).preimage
        (hview.comp continuous_subtype_val)
  obtain ⟨q, hq, u, hu, hlim⟩ := exists_joint_cluster (l := l) hKc (fun a => step (choose a) θ)
    (Eventually.of_forall fun a => hK.invariant (choose a) hθ)
  rw [hK.observable_eq hcont hdec hθ hq]
  exact ciSup_le (hforward q u hu hlim)

/-- A finite right average cannot increase a central localized test cap:
the fixed central diagonal moves through the assembled column. -/
theorem central_average_test_le {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq n] [DecidableEq ι] (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P)
    (a : ι → P) (z : P) (hz : ∀ i, a i * z = z * a i)
    (ha : IsStarProjection (initialSum a))
    (X : Matrix m n P) (hX : ‖represented ρ X‖ ≤ 1) {C : ℝ}
    (hcap : ∀ Y : Matrix m (ι × n) P, ‖represented ρ Y‖ ≤ 1 →
      ‖represented ρ (Y.map S * scalarDiagonal (ι × n) z)‖ ≤ C) :
    ‖represented ρ (X.map (entryAverage S a) * scalarDiagonal n z)‖ ≤ C := by
  have hcomm : blockCol (n := n) a * scalarDiagonal n z =
      scalarDiagonal (ι × n) z * blockCol (n := n) a := by
    ext ij k
    simp only [scalarDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, blockCol, ite_mul,
      mul_ite, zero_mul, mul_zero, hz]
  have he : X.map (entryAverage S a) * scalarDiagonal n z =
      ((blockRow a X).map S * scalarDiagonal (ι × n) z) * blockCol a := by
    rw [← evaluated_blockRow_mul_blockCol, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  rw [he, represented_mul]
  have hb := hcap (blockRow a X) ((norm_represented_blockRow_le ρ a ha X).trans hX)
  refine (opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_represented_blockCol_le ρ a ha) (norm_nonneg _)).trans
    (by simpa only [mul_one] using hb)

/-- Realize the values of an algebra-valued map as concrete WOT coordinates. -/
noncomputable def liftMap (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P) :
    P → (H →WOT[ℂ] H) := fun x => .ofCLM (ρ (S x))

/-- Evaluation of the test on represented data with the explicit multiplication
diagonal on the input Hilbert index. -/
theorem observable_liftMap (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P)
    (p : P) (d : RectTest P) :
    observable (ρ p) d (liftMap ρ S) =
      letI := d.rowFinite
      letI := d.colFinite
      letI := Classical.decEq d.cols
      ‖represented ρ (d.matrix.map S * scalarDiagonal d.cols p)‖ := by
  unfold observable liftMap
  simp only [testOp_of_represented, ContinuousLinearMapWOT.toCLM_ofCLM]

set_option maxHeartbeats 800000 in
/-- The central observable is nonincreasing under the finite normalized
column action, when the test supremum is bounded at the starting map. -/
theorem centralSup_decreases_under_average {ι : Type} [Fintype ι]
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P) (a : ι → P) (z : P)
    (hz : ∀ i, a i * z = z * a i)
    (ha : IsStarProjection (initialSum a)) [Nonempty (TestIndex ρ)]
    (hS : BddAbove (Set.range fun i : TestIndex ρ => observable (ρ z) i.val (liftMap ρ S))) :
    localizedSup ρ (ρ z) (liftMap ρ (entryAverage S a)) ≤ localizedSup ρ (ρ z) (liftMap ρ S) := by
  classical
  apply ciSup_le
  intro d
  let : Fintype d.val.rows := d.val.rowFinite
  let : Fintype d.val.cols := d.val.colFinite
  let : DecidableEq d.val.cols := Classical.decEq d.val.cols
  have hd : ‖represented ρ d.val.matrix‖ ≤ 1 := d.property
  change observable (ρ z) d.val (liftMap ρ (entryAverage S a)) ≤ _
  rw [observable_liftMap]
  refine central_average_test_le ρ S a z hz ha _ hd ?_
  intro Y hY
  let e : RectTest P := ⟨d.val.rows, ι × d.val.cols, inferInstance, inferInstance, Y⟩
  have he : testInputNorm ρ e ≤ 1 := hY
  have h := le_ciSup hS (⟨e, he⟩ : TestIndex ρ)
  change observable (ρ z) e (liftMap ρ S) ≤ _
    at h
  rw [observable_liftMap] at h
  have hD : Classical.decEq (ι × d.val.cols) = (inferInstance : DecidableEq (ι × d.val.cols)) :=
    Subsingleton.elim _ _
  change ‖represented ρ (Y.map S *
    @scalarDiagonal P _ (ι × d.val.cols) (Classical.decEq _) z)‖ ≤ _ at h
  rw [hD] at h
  exact h

set_option maxHeartbeats 800000 in
/-- Forward localized bound for a joint compact orbit. The chosen column
prefixes refine one and the same filter for all test sizes and all entries.
The initial supports and their strong exhaustion are separate inputs,
supplied by CentralSupportColumns and CentralSupportSOT. -/
theorem localizedSup_le_of_prefixes {Ω T Act : Type*} [TopologicalSpace T]
    {l : Filter Ω} [NeBot l] {step : Act → T → T} {K : Set T}
    (hKc : IsCompact K) (hK : ExpectationGap.MinimalOrbit.IsMinimalInvariant step K)
    (choose : Ω → Act) (view : T → P → H →WOT[ℂ] H) (hview : Continuous view)
    (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : P → P) (p z : P) (hp : IsStarProjection p)
    {κ : Ω → Type} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] (v : ∀ k, κ k → P)
    (hvp : ∀ k i, p * v k i = v k i) (hvz : ∀ k i, v k i * z = v k i)
    (hs : ∀ k, IsStarProjection (initialSum (v k)))
    [Nonempty (TestIndex ρ)]
    (hbdd : ∀ θ ∈ K, BddAbove (Set.range fun i : TestIndex ρ => observable (ρ z) i.val (view θ)))
    (hdec : ∀ i θ, θ ∈ K → localizedSup ρ (ρ z) (view (step i θ)) ≤ localizedSup ρ (ρ z) (view θ))
    {θ : T} (hθ : θ ∈ K)
    (hstep : ∀ k, view (step (choose k) θ) = liftMap ρ (entryAverage S (residualColumn (v k))))
    {C G : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (m n : Type) [Fintype m] [Fintype n] (Y : Matrix m n P),
      ‖represented ρ (Y.map S)‖ ≤ C * ‖represented ρ Y‖)
    (hG : ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] (k : Ω)
      (Y : Matrix m (κ k × n) P), ‖represented ρ Y‖ ≤ 1 →
      ‖represented ρ (((Y * scalarDiagonal (κ k × n) p).map S) *
        scalarDiagonal (κ k × n) p)‖ ≤ G)
    (hzero : ∀ (n : Type) [Fintype n] [DecidableEq n] (x : PiLp 2 fun _ : n => H),
      Tendsto (fun k => hilbertDiagonal (ρ (residual (v k) * z)) x) l (𝓝 0)) :
    localizedSup ρ (ρ z) (view θ) ≤ G := by
  refine localizedSup_le_of_joint_cluster (l := l) hKc hK choose view hview ρ (ρ z) hbdd hdec hθ ?_
  intro q u hu hlim i
  let d := i.val
  let : Fintype d.rows := d.rowFinite
  let : Fintype d.cols := d.colFinite
  let : DecidableEq d.cols := Classical.decEq d.cols
  have hi : ‖represented ρ d.matrix‖ ≤ 1 := i.property
  have ht := ((continuous_testOp d.matrix (ρ z)).comp hview).tendsto q
  have hT := ht.comp hlim
  have hQ : Tendsto (fun k => ContinuousLinearMapWOT.ofCLM (represented ρ
      (d.matrix.map (entryAverage S (residualColumn (v k))) * scalarDiagonal d.cols z)))
      (u : Filter Ω) (𝓝 (testOp d.matrix (ρ z) (view q))) := by
    change Tendsto (fun k => testOp d.matrix (ρ z) (view (step (choose k) θ)))
      (u : Filter Ω) (𝓝 (testOp d.matrix (ρ z) (view q))) at hT
    have he : (fun k => testOp d.matrix (ρ z) (view (step (choose k) θ))) =
        (fun k => ContinuousLinearMapWOT.ofCLM (represented ρ
          (d.matrix.map (entryAverage S (residualColumn (v k))) * scalarDiagonal d.cols z))) := by
      funext k
      rw [hstep]
      exact testOp_of_represented ρ (entryAverage S (residualColumn (v k))) d.matrix z
    rwa [he] at hT
  change ‖(testOp d.matrix (ρ z) (view q)).toCLM‖ ≤ G
  exact localized_test_bound_of_cluster (l := (u : Filter Ω)) ρ S v p z hp hvp hvz hs d.matrix hi hC
    (hS d.rows d.cols) (hG d.rows d.cols) (fun x => (hzero d.cols x).mono_left hu) hQ

end ExpectationGap.CentralOrbitBridge
