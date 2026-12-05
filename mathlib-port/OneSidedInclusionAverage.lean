import OneSidedModuleAverage
import NormalAveragingLimit

/-! Extend simultaneous right averaging from P→P to N→P for a concrete
unital von Neumann inclusion, by applying the common column filter to
every right translate x⋅P. -/

open Set Filter ContinuousLinearMap
open scoped Topology Matrix BigOperators CStarAlgebra

namespace ExpectationGap.OneSidedInclusionAverage
open ColumnOrbit ColumnRectangularBound PointwiseWOT CentralOrbitBridge
  LocalizedColumnBound LocalizedRightModularity ColumnResidualWOT OneSidedModuleAverage
open RectangularObservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H
local notation "ρ" => M.toStarSubalgebra.subtype
local notation "ρN" => N.toStarSubalgebra.subtype
local notation "PW" => A → (H →WOT[ℂ] H)
local notation "idStar" => (StarAlgHom.id ℂ P)

variable (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
/-- The indicated star map acts literally as inclusion on the common Hilbert space. -/
def IsConcreteInclusion : Prop :=
  ∀ b : P, ρN (j b) = ρ b

/-- The canonical inclusion of concrete subalgebras fixes every ambient operator. -/
theorem isConcreteInclusion_inclusion (h : M.toStarSubalgebra ≤ N.toStarSubalgebra) :
    IsConcreteInclusion M N (StarSubalgebra.inclusion h) := fun _ => rfl

variable (hj : IsConcreteInclusion M N j)

include j hj in
private noncomputable def inclusionCLM : P →L[ℂ] A :=
  j.toAlgHom.toLinearMap.mkContinuous 1 fun b => by
    rw [one_mul]
    change ‖ρN (j b)‖ ≤ ‖ρ b‖
    rw [hj b]

include j hj in
private noncomputable def translate (S : A →L[ℂ] P) (x : A) : P →L[ℂ] P :=
  S.comp ((ContinuousLinearMap.mul ℂ A x).comp (inclusionCLM M N j hj))

private theorem translate_apply (S : A →L[ℂ] P) (x : A) (y : P) :
    translate M N j hj S x y = S (x * j y) := rfl

include j hj in
private theorem represented_translate_input (x : A) {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n P) :
    represented ρN (B.map fun b => x * j b) =
      (hilbertDiagonal (J := m) (ρN x)).comp (represented ρ B) := by
  have h₁ : B.map (fun b => x * j b) =
      ColumnAveraging.scalarDiagonal m x * B.map j := by
    apply Matrix.ext
    intro i k
    simp [ColumnAveraging.scalarDiagonal, Matrix.mul_apply, Matrix.diagonal_apply]
  have h₂ : represented ρN (B.map j) = represented ρ B := by
    unfold represented
    congr 1
    funext i k
    exact hj (B i k)
  rw [h₁, represented_mul, represented_scalarDiagonal, h₂]

omit [CompleteSpace H] in
private theorem norm_diag_le {m : Type} [Fintype m] [DecidableEq m] (x : Op) :
    ‖hilbertDiagonal (J := m) x‖ ≤ ‖x‖ := by
  have he : hilbertDiagonal (J := m) x = diagonalOp m x := by
    ext u i
    rw [hilbertDiagonal_apply, diagonalOp_apply]
  rw [he]
  exact norm_diagonalOp_le x

set_option maxHeartbeats 800000 in
include j hj in
private theorem translate_rectangularBound (S : A →L[ℂ] P) {C : ℝ} (hC : 0 ≤ C)
    (hS : RectangularBound (N := N) C (ofBoundedLinearMap M S)) (x : A) :
    RectangularBound (N := M) (C * ‖x‖) (liftMap ρ (translate M N j hj S x)) := by
  intro m n B
  have h := hS m n (B.map fun b => x * j b)
  change ‖represented ρ ((B.map fun b => x * j b).map S)‖ ≤
    C * ‖represented ρN (B.map fun b => x * j b)‖ at h
  change ‖represented ρ (B.map (translate M N j hj S x))‖ ≤
    C * ‖x‖ * ‖represented ρ B‖
  have hB : B.map (translate M N j hj S x) = (B.map fun b => x * j b).map S := by
    apply Matrix.ext
    intro i k
    rfl
  rw [hB]
  refine h.trans ?_
  rw [represented_translate_input M N j hj, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans ?_) hC
  exact mul_le_mul_of_nonneg_right (norm_diag_le (ρN x)) (norm_nonneg _)

omit hj in
private theorem step_at_translate (φ : PW) (a : RightColumn P) (x : A) (y : P) :
    step (N := M) (M := M) idStar a (fun b => φ (x * j b)) y =
      step (N := N) (M := M) j a φ (x * j y) := by
  apply ContinuousLinearMapWOT.toCLM_injective
  rw [step_toCLM_apply, step_toCLM_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (φ (x * j (y * star (a.entry i)))).toCLM * _ =
    (φ ((x * j y) * j (star (a.entry i)))).toCLM * _
  rw [map_mul, mul_assoc]


include hj in
set_option maxHeartbeats 1400000 in
/-- A single nontrivial filter of normalized columns works for any
set-indexed family of completely bounded maps on a larger concrete
algebra. The right-module cluster maps retain the same matrix norm
caps and take values in the original smaller algebra. -/
theorem exists_rightModule_common_column_filter_of_inclusion {τ : Type*}
    (C : τ → ℝ) (hC : ∀ t, 0 ≤ C t) (S : τ → A →L[ℂ] P)
    (hcb : ∀ t, RectangularBound (N := N) (C t) (ofBoundedLinearMap M (S t))) :
    ∃ (R : τ → A →L[ℂ] P) (l : Filter (RightColumn P)), NeBot l ∧
      Tendsto (fun a => familyStep (N := N) (M := M) j a
        (fun t => ofBoundedLinearMap M (S t))) l (𝓝 (fun t => ofBoundedLinearMap M (R t))) ∧
      (∀ t, RectangularBound (N := N) (C t) (ofBoundedLinearMap M (R t))) ∧
      (∀ t (x : A) (y : P), R t (x * j y) = R t x * y) := by
  classical
  let C' : τ × A → ℝ := fun q => C q.1 * ‖q.2‖
  let S' : τ × A → P →L[ℂ] P := fun q => translate M N j hj (S q.1) q.2
  have hC' (q : τ × A) : 0 ≤ C' q := mul_nonneg (hC q.1) (norm_nonneg q.2)
  have hS' (q : τ × A) :
      RectangularBound (N := M) (C' q) (liftMap ρ (S' q)) :=
    translate_rectangularBound M N j hj (S q.1) (hC q.1) (hcb q.1) q.2
  obtain ⟨T, l, hl, hlim, _, hmodule⟩ :=
    exists_rightModule_common_column_filter M C' hC' S' hS'
  let : NeBot l := hl
  let f : τ → PW := fun t => ofBoundedLinearMap M (S t)
  let F : τ → PW := fun t x => liftMap ρ (T (t, x)) 1
  have htranslate (t : τ) (x : A) (y : P) :
      Tendsto (fun a => familyStep j a f t (x * j y)) l
        (𝓝 (liftMap ρ (T (t, x)) y)) := by
    have h := (((continuous_apply y).comp (continuous_apply (t, x))).tendsto _).comp hlim
    apply h.congr' (Eventually.of_forall fun a => ?_)
    change step (N := M) (M := M) idStar a (liftMap ρ (S' (t, x))) y =
      step (N := N) (M := M) j a (f t) (x * j y)
    have he : liftMap ρ (S' (t, x)) = (fun b => f t (x * j b)) := rfl
    rw [he]
    exact step_at_translate M N j (f t) a x y
  have hout : Tendsto (fun a => familyStep j a f) l (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro t
    apply tendsto_pi_nhds.mpr
    intro x
    simpa only [F, map_one, mul_one] using htranslate t x (1 : P)
  have hf (t : τ) : f t ∈ rectangularBall N M (C t) :=
    ⟨(mem_pointwiseBall_iff (hC t)).mpr
      ⟨S t, (S t).opNorm_le_bound (hC t) (fun x => (hcb t).pointwise x), rfl⟩, hcb t⟩
  have hball : F ∈ {g : τ → PW | ∀ t, g t ∈ rectangularBall N M (C t)} :=
    (isCompact_family_rectangularBall N M C).isClosed.mem_of_tendsto hout
      (Eventually.of_forall fun a t => step_mem_rectangularBall j a (hf t)
        (preservesRectangularBound j a (C t) (f t) (hf t)))
  have hall (t : τ) : ∃ R : A →L[ℂ] P, ofBoundedLinearMap M R = F t := by
    obtain ⟨R, _, hR⟩ := (mem_pointwiseBall_iff (hC t)).mp (hball t).1
    exact ⟨R, hR⟩
  choose R hR using hall
  refine ⟨R, l, hl, ?_, (fun t => (hR t).symm ▸ (hball t).2), ?_⟩
  · rw [funext hR]
    exact hout
  · intro t x y
    have hr (w : A) : R t w = T (t, w) 1 := by
      apply Subtype.ext
      exact congrArg ContinuousLinearMapWOT.toCLM (congrFun (hR t) w)
    have hF : Tendsto (fun a => familyStep j a f t (x * j y)) l (𝓝 (F t (x * j y))) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hout t) (x * j y))
    have he := tendsto_nhds_unique hF (htranslate t x y)
    have hT : T (t, x * j y) 1 = T (t, x) y := by
      apply Subtype.ext
      exact congrArg ContinuousLinearMapWOT.toCLM he
    rw [hr, hr, hT, ← hmodule (t, x) 1 y, one_mul]


include hj in
set_option maxHeartbeats 550000 in
/-- A universal filter works for every rectangularly bounded map and all
of its nonnegative rectangular caps, including maps formed from a
previous right limit. -/
theorem exists_universal_rightModule_column_filter :
    ∃ l : Filter (RightColumn P), NeBot l ∧
      ∀ (q : A →L[ℂ] P) (C : ℝ), 0 ≤ C →
        RectangularBound (N := N) C (ofBoundedLinearMap M q) →
        ∃ R : A →L[ℂ] P,
          Tendsto (fun a => step (N := N) (M := M) j a (ofBoundedLinearMap M q))
            l (𝓝 (ofBoundedLinearMap M R)) ∧
          RectangularBound (N := N) C (ofBoundedLinearMap M R) ∧
          ∀ (x : A) (y : P), R (x * j y) = R x * y := by
  let τ := {s : ℝ × (A →L[ℂ] P) |
    0 ≤ s.1 ∧ RectangularBound (N := N) s.1 (ofBoundedLinearMap M s.2)}
  obtain ⟨R, l, hl, hlim, hr, hmod⟩ :=
    exists_rightModule_common_column_filter_of_inclusion M N j hj
      (fun t : τ => t.val.1) (fun t => t.property.1)
      (fun t => t.val.2) (fun t => t.property.2)
  refine ⟨l, hl, fun q C hC hq => ?_⟩
  let t : τ := ⟨(C, q), hC, hq⟩
  exact ⟨R t, tendsto_pi_nhds.mp hlim t, hr t, hmod t⟩


section ScalarNormalityInterface

open NormalAveragingUniform NormalAveragingLimit ConcreteVectorState

private noncomputable def finColumn (a : RightColumn P) : FiniteColumn M :=
  ⟨Fintype.card a.Index, fun i => a.entry ((Fintype.equivFin a.Index).symm i), by
    let e := Fintype.equivFin a.Index
    change (∑ i, (fun k => star (a.entry k) * a.entry k) (e.symm i)) = 1
    exact (Equiv.sum_comp e.symm (fun k => star (a.entry k) * a.entry k)).trans a.normalized⟩

private theorem ofBounded_apply_step (hMN : M ≤ N) (q : A →L[ℂ] P) (a : RightColumn P)
    (x : A) :
    (normToWOT M (average hMN q (finColumn M a) x)).val =
      step (N := N) (M := M) (StarSubalgebra.inclusion (fun _ hx => hMN hx)) a
        (ofBoundedLinearMap M q) x := by
  apply ContinuousLinearMapWOT.toCLM_injective
  rw [step_toCLM_apply]
  change (average hMN q (finColumn M a) x).val = _
  rw [average_val]
  let e := Fintype.equivFin a.Index
  let g (k : a.Index) : Op := (q (x * included hMN (star (a.entry k)))).val * (a.entry k).val
  change (∑ i, g (e.symm i)) = ∑ i, g i
  exact Equiv.sum_comp e.symm g

/-- Convert the common WOT convergence and matrix cap to the exact normalized
Fin-column cluster interface used in the independent scalar-normality proof. -/
noncomputable def clusterOfAverages_of_right_column_tendsto (hMN : M ≤ N)
    (q R : A →L[ℂ] P) {C : ℝ}
    (hq : RectangularBound (N := N) C (ofBoundedLinearMap M q))
    {l : Filter (RightColumn P)} [NeBot l]
    (hlim : Tendsto (fun a => step (N := N) (M := M)
      (StarSubalgebra.inclusion (fun _ hx => hMN hx)) a (ofBoundedLinearMap M q))
      l (𝓝 (ofBoundedLinearMap M R))) :
    ClusterOfAverages l hMN q R := by
  let j' : P →⋆ₐ[ℂ] A := StarSubalgebra.inclusion (fun _ hx => hMN hx)
  have hpoint (x : A) : Tendsto (fun a => normToWOT M (average hMN q (finColumn M a) x))
      l (𝓝 (normToWOT M (R x))) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun a => (normToWOT M (average hMN q (finColumn M a) x)).val)
      l (𝓝 (ofBoundedLinearMap M R x))
    simpa only [ofBounded_apply_step] using (tendsto_pi_nhds.mp hlim x)
  have hq' : ofBoundedLinearMap M q ∈ rectangularBall N M C := by
    refine ⟨⟨fun x => ⟨(q x).property, hq.pointwise x⟩, ?_⟩, hq⟩
    let L : A →ₗ[ℂ] H →WOT[ℂ] H :=
      (ContinuousLinearMapWOT.linearEquiv ℂ).symm.toLinearMap.comp
        ((ρ).toAlgHom.toLinearMap.comp q.toLinearMap)
    exact ⟨L, rfl⟩
  refine clusterOfTendsto q R (finColumn M) hpoint (fun x => ⟨C * ‖x‖, Eventually.of_forall fun a => ?_⟩)
  have hb := (preservesRectangularBound j' a C (ofBoundedLinearMap M q) hq').pointwise x
  rw [← ofBounded_apply_step M N hMN q a x] at hb
  exact hb

end ScalarNormalityInterface


section RowInterface

open NormalAveragingUniform NormalAveragingRowBound

omit [CompleteSpace H] in
private theorem norm_rectangle_unit_row {I : Type} [Fintype I] (r : I → Op) :
    ‖rectangle (fun (_ : Unit) i => r i)‖ = ‖row r‖ := by
  let B := rectangle (fun (_ : Unit) i => r i)
  have hB (u : PiLp 2 fun _ : I => H) : ‖B u‖ = ‖row r u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
    have hw : B u () = row r u := by
      rw [row_apply]
      exact rectangle_apply _ _ _
    rw [hw]
  change ‖B‖ = _
  apply le_antisymm
  · refine B.opNorm_le_bound (row r).opNorm_nonneg fun u => ?_
    rw [hB]
    exact (row r).le_opNorm u
  · refine (row r).opNorm_le_bound B.opNorm_nonneg fun u => ?_
    rw [← hB]
    exact B.le_opNorm u

/-- The row estimate used by the scalar normality argument follows from
the same genuine finite rectangular Hilbert-space bound. -/
theorem rowAmplificationBound_of_rectangularBound (q : A →L[ℂ] P) {C : ℝ}
    (hq : RectangularBound (N := N) C (ofBoundedLinearMap M q)) :
    RowAmplificationBound q C := by
  intro I _ s
  have h := rectangularBound_of_finite hq (fun (_ : Unit) i => s i)
  change ‖rectangle (fun (_ : Unit) i => ρ (q (s i)))‖ ≤
    C * ‖rectangle (fun (_ : Unit) i => ρN (s i))‖ at h
  change ‖row (fun i => ρ (q (s i)))‖ ≤ C * ‖row (fun i => ρN (s i))‖
  simpa only [norm_rectangle_unit_row] using h

end RowInterface

end ExpectationGap.OneSidedInclusionAverage
