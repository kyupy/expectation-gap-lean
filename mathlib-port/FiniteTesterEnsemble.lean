import FiniteCoarsePartition
import ConcreteNormalJordan
import PinchRefinementContradiction

/-!
# From a concrete tracial tester to a fixed finite ensemble

For a projection `r`, the scalar functional on the source is the trace of
the tested element compressed to `r`. Its norm is at most
`‖T‖ * τ(r)`; over a partition the sum of these bounds is `‖T‖`.
Traciality supplies the signed fiber identities under refinement.
-/

noncomputable section
open scoped BigOperators ComplexOrder Topology

namespace Candidate2FiniteTester

open Candidate2ScalarJordan Candidate2ConcreteNormalJordan Candidate2FiniteCoarse
open Candidate2SignedRefinement
open ExpectationGap.ConcreteVectorState

section Abstract

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The source functional obtained by testing in the trace corner of `r`. -/
def tested (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ) (r : B) : A →L[ℂ] ℂ :=
  (toPositiveContinuous (compressed τ.toPositiveLinearMap r)).toContinuousLinearMap.comp T

@[simp]
theorem tested_apply (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ) (r : B) (x : A) :
    tested T τ r x = τ (star r * T x * r) := rfl

/-- For a trace and a projection the corner functional is linear in the
projection variable, since it equals the one-sided expression. -/
theorem tested_eq_leftTrace (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ)
    (hτ : ∀ a b : B, τ (a * b) = τ (b * a)) {r : B} (hr : IsStarProjection r) (x : A) :
    tested T τ r x = τ (r * T x) := by
  rw [tested_apply, hr.isSelfAdjoint.star_eq, hτ (r * T x) r, ← mul_assoc, hr.isIdempotentElem.eq]

theorem tested_map_star (T : A →L[ℂ] B) (hT : ∀ x : A, T (star x) = star (T x))
    (τ : B →P[ℂ] ℂ) (r : B) (x : A) :
    tested T τ r (star x) = star (tested T τ r x) := by
  simp only [tested_apply, hT, ← map_star, star_mul, star_star, mul_assoc]

/-- Norm control needs only positivity of the trace state, not traciality. -/
theorem norm_tested_le (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ) {r : B} (hr : IsStarProjection r) :
    ‖tested T τ r‖ ≤ ‖T‖ * (τ r).re := by
  let w := toPositiveContinuous (compressed τ.toPositiveLinearMap r)
  have hw : ‖(w : B →L[ℂ] ℂ)‖ = (τ r).re := by
    have h := congrArg Complex.re (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one w)
    change ‖(w : B →L[ℂ] ℂ)‖ = (τ (star r * 1 * r)).re at h
    rwa [hr.isSelfAdjoint.star_eq, mul_one, hr.isIdempotentElem.eq] at h
  exact ((w : B →L[ℂ] ℂ).opNorm_comp_le T).trans_eq (by rw [hw, mul_comm])

/-- The tested diagonal coefficient sees the full effect floor on its own projection. -/
theorem re_tested_floor (j : B →⋆ₐ[ℂ] A) (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ)
    {δ : ℝ} (hfloor : ∀ r : B, 0 ≤ r → r ≤ 1 → r - algebraMap ℝ B δ ≤ T (j r))
    {r : B} (hr : IsStarProjection r) :
    (1 - δ) * (τ r).re ≤ (tested T τ r (j r)).re := by
  have h := hfloor r hr.nonneg (sub_nonneg.mp hr.one_sub_nonneg)
  have hh := τ.mono (star_left_conjugate_le_conjugate h r)
  have hleft : star r * (r - algebraMap ℝ B δ) * r = (1 - δ) • r := by
    rw [hr.isSelfAdjoint.star_eq, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul,
      mul_smul_comm, mul_one, smul_mul_assoc, hr.isIdempotentElem.eq, hr.isIdempotentElem.eq,
      sub_smul, one_smul]
  have hhr : (τ (star r * (r - algebraMap ℝ B δ) * r)).re ≤
      (τ (star r * T (j r) * r)).re := (Complex.le_def.mp hh).1
  rw [hleft, ← Complex.coe_smul, map_smul] at hhr
  simpa only [tested_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hhr

omit [StarOrderedRing B] in
theorem sum_trace_mass {I : Type*} [Fintype I] (τ : B →P[ℂ] ℂ) (hτ : τ 1 = 1)
    (r : I → B) (hr : ∑ i, r i = 1) : ∑ i, (τ (r i)).re = 1 := by
  calc
    _ = (∑ i, τ (r i)).re := (map_sum Complex.reAddGroupHom (fun i ↦ τ (r i)) Finset.univ).symm
    _ = 1 := by rw [← map_sum, hr, hτ, Complex.one_re]

/-- A whole partition costs at most the norm of the tester. -/
theorem sum_norm_tested_le {I : Type*} [Fintype I] (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ)
    (hτ : τ 1 = 1) (r : I → B) (hr : ∑ i, r i = 1) (hproj : ∀ i, IsStarProjection (r i)) :
    ∑ i, ‖tested T τ (r i)‖ ≤ ‖T‖ := calc
  _ ≤ ∑ i, ‖T‖ * (τ (r i)).re := Finset.sum_le_sum fun i _ ↦ norm_tested_le T τ (hproj i)
  _ = _ := by rw [← Finset.mul_sum, sum_trace_mass τ hτ r hr, mul_one]

/-- The aggregate signed score on a partition is bounded below by the floor. -/
theorem sum_re_tested_floor {I : Type*} [Fintype I] (j : B →⋆ₐ[ℂ] A)
    (T : A →L[ℂ] B) (τ : B →P[ℂ] ℂ) (hτ : τ 1 = 1)
    (r : I → B) (hr : ∑ i, r i = 1) (hproj : ∀ i, IsStarProjection (r i))
    {δ : ℝ} (hfloor : ∀ r : B, 0 ≤ r → r ≤ 1 → r - algebraMap ℝ B δ ≤ T (j r)) :
    1 - δ ≤ (∑ i, tested T τ (r i) (j (r i))).re := calc
  _ = ∑ i, (1 - δ) * (τ (r i)).re := by rw [← Finset.mul_sum, sum_trace_mass τ hτ r hr, mul_one]
  _ ≤ ∑ i, (tested T τ (r i) (j (r i))).re := Finset.sum_le_sum fun i _ ↦
    re_tested_floor j T τ hfloor (hproj i)
  _ = _ := (map_sum Complex.reAddGroupHom _ Finset.univ).symm

end Abstract

section Concrete

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- A concrete tester continuous from ultraweak to ultraweak topology. -/
def IsNormalTester (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) : Prop :=
  Continuous[ultraweakTopology M, ultraweakTopology P]
    (fun X : WOTCarrier M ↦ normToWOT P (T (wotToNorm M X)))

/-- The trace coefficient of an ultraweakly continuous tester is a normal scalar map. -/
theorem tested_isUltraweak (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hT : IsNormalTester M P T)
    (τ : P.toStarSubalgebra →P[ℂ] ℂ) (hτ : IsUltraweak P τ)
    {r : P.toStarSubalgebra} (hr : IsStarProjection r) : IsUltraweak M (tested T τ r) := by
  unfold IsUltraweak
  simp only [tested_apply, hr.isSelfAdjoint.star_eq]
  exact @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) inferInstance
    _ _ (isUltraweak_compress P hτ r) hT

/-- A signed cell with both actual normal Jordan pieces. -/
structure NormalSplit (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ) where
  split : Split M.toStarSubalgebra
  signed_eq : ∀ x : M.toStarSubalgebra, split.signed x = f x
  plus_normal : IsUltraweak M split.plus
  minus_normal : IsUltraweak M split.minus

/-- The normal Jordan projection supplies the exact inputs of signed
finite refinement, by taking the complement as negative cut. -/
theorem exists_normalSplit (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ∀ x : M.toStarSubalgebra, f (star x) = star (f x)) (hn : IsUltraweak M f) :
    Nonempty (NormalSplit M f) := by
  obtain ⟨p, m, q, hs, _, _, hp, hm, hq, hp0, hm0⟩ := exists_ultraweak_jordan_projection M f hf hn
  let s : Split M.toStarSubalgebra :=
    { plus := p.toPositiveLinearMap
      minus := m.toPositiveLinearMap
      cut := 1 - q
      cut_nonneg := hq.one_sub_nonneg
      cut_le_one := sub_le_self _ hq.nonneg
      plus_cut_zero := hp0
      minus_compl_zero := by rw [sub_sub_cancel]; exact hm0 }
  exact ⟨⟨s, fun x ↦ (hs x).symm, hp, hm⟩⟩

/-- All inputs used by the finite tracial branch. The effect floor is
kept separate so it can come from either normal tester defect. -/
structure TestData (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) where
  j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra
  T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra
  T_star : ∀ x : M.toStarSubalgebra, T (star x) = star (T x)
  T_normal : IsNormalTester M P T
  τ : P.toStarSubalgebra →P[ℂ] ℂ
  τ_tracial : ∀ a b : P.toStarSubalgebra, τ (a * b) = τ (b * a)
  τ_one : τ 1 = 1
  τ_normal : IsUltraweak P τ

variable {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra K}

private abbrev Geo (P : VonNeumannAlgebra K) := Candidate2Refinement.Partition P.toStarSubalgebra

private def enum (C : Geo P) : Fin (Fintype.card C.I) ≃ C.I := (Fintype.equivFin C.I).symm

private theorem sum_enum (C : Geo P) : ∑ i, C.e (enum C i) = 1 :=
  (Fintype.sum_equiv (enum C) (fun i ↦ C.e (enum C i)) C.e (fun _ ↦ rfl)).trans C.sum_eq

/-- Each geometric cell is assigned its actual normal scalar Jordan split. -/
def TestData.cell (D : TestData M P) (r : P.toStarSubalgebra) (hr : IsStarProjection r) :
    NormalSplit M (tested D.T D.τ r) :=
  Classical.choice
    (exists_normalSplit M _ (tested_map_star D.T D.T_star D.τ r)
      (tested_isUltraweak M P D.T D.T_normal D.τ D.τ_normal hr))

/-- Pass from a geometric projection partition to the signed finite partition. -/
def TestData.signedPartition (D : TestData M P) (C : Geo P) :
    Candidate2FiniteCoarse.Partition M.toStarSubalgebra where
  size := Fintype.card C.I
  piece i := (D.cell (C.e (enum C i)) (C.projection (enum C i))).split

/-- The signed functional of an enumerated cell is the trace corner of the tester. -/
theorem TestData.signedPartition_eq (D : TestData M P) (C : Geo P) (i : Fin (D.signedPartition C).size)
    (x : M.toStarSubalgebra) :
    ((D.signedPartition C).piece i).signed x = tested D.T D.τ (C.e (enum C i)) x :=
  (D.cell (C.e (enum C i)) (C.projection (enum C i))).signed_eq x

/-- Every actual partition has the same signed norm budget. -/
theorem TestData.signedBudget_le (D : TestData M P) (C : Geo P) :
    (D.signedPartition C).signedBudget ≤ ‖D.T‖ := by
  have heq (i : Fin (D.signedPartition C).size) :
      ((D.signedPartition C).piece i).signed = tested D.T D.τ (C.e (enum C i)) :=
    ContinuousLinearMap.ext (D.signedPartition_eq C i)
  simp only [Candidate2FiniteCoarse.Partition.signedBudget, heq]
  exact sum_norm_tested_le D.T D.τ D.τ_one (fun i ↦ C.e (enum C i))
    (sum_enum C) (fun i ↦ C.projection (enum C i))

/-- The coarse state obtained by summing its Jordan positives is normal. -/
theorem TestData.positive_normal (D : TestData M P) (C : Geo P) :
    IsUltraweak M (D.signedPartition C).positive := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  change Continuous (fun X : WOTCarrier M ↦ (D.signedPartition C).positive (wotToNorm M X))
  simp only [Candidate2FiniteCoarse.Partition.positive, sum_apply]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (D.cell (C.e (enum C i)) (C.projection (enum C i))).plus_normal

/-- A geometric refinement is a signed refinement: the proof uses the
actual trace identity and the exact sum of fine projections in each fiber. -/
theorem TestData.signedRefines (D : TestData M P) {F C : Geo P} (h : Candidate2Refinement.Refines F C) :
    Nonempty (Candidate2FiniteCoarse.Refines (D.signedPartition C) (D.signedPartition F)) := by
  classical
  obtain ⟨parent, hparent⟩ := h
  let par : Fin (D.signedPartition F).size → Fin (D.signedPartition C).size :=
    fun i ↦ (enum C).symm (parent (enum F i))
  refine ⟨⟨par, fun i x ↦ ?_⟩⟩
  rw [D.signedPartition_eq]
  have hreindex :
      (∑ k ∈ Finset.univ with par k = i, tested D.T D.τ (F.e (enum F k)) x) =
        ∑ k ∈ Finset.univ with parent k = enum C i, tested D.T D.τ (F.e k) x := by
    refine Finset.sum_equiv (enum F) (fun k ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, par]
    exact (enum C).symm_apply_eq
  calc
    tested D.T D.τ (C.e (enum C i)) x = D.τ (C.e (enum C i) * D.T x) :=
      tested_eq_leftTrace D.T D.τ D.τ_tracial (C.projection (enum C i)) x
    _ = D.τ ((∑ k ∈ Finset.univ with parent k = enum C i, F.e k) * D.T x) := by
      rw [Candidate2Refinement.sum_fiber_eq_coarse F C parent hparent]
    _ = ∑ k ∈ Finset.univ with parent k = enum C i, D.τ (F.e k * D.T x) := by
      rw [Finset.sum_mul, map_sum]
    _ = ∑ k ∈ Finset.univ with parent k = enum C i, tested D.T D.τ (F.e k) x := by
      exact Finset.sum_congr rfl fun k _ ↦
        (tested_eq_leftTrace D.T D.τ D.τ_tracial (F.projection k) x).symm
    _ = _ := hreindex.symm.trans (Finset.sum_congr rfl fun k _ ↦ (D.signedPartition_eq F k x).symm)

/-- The positive Jordan scores dominate the original signed diagonal scores. -/
theorem TestData.positive_score_floor (D : TestData M P) (C : Geo P)
    {δ : ℝ} (hfloor : ∀ r : P.toStarSubalgebra, 0 ≤ r → r ≤ 1 →
      r - algebraMap ℝ P.toStarSubalgebra δ ≤ D.T (D.j r)) :
    1 - δ ≤ (∑ i : Fin (D.signedPartition C).size,
      ((D.signedPartition C).piece i).plus (D.j (C.e (enum C i)))).re := by
  let r := fun i : Fin (D.signedPartition C).size ↦ C.e (enum C i)
  have hbase := sum_re_tested_floor D.j D.T D.τ D.τ_one r (sum_enum C)
    (fun i ↦ C.projection (enum C i)) hfloor
  refine hbase.trans ?_
  change (∑ i, tested D.T D.τ (r i) (D.j (r i))).re ≤
    (∑ i : Fin (D.signedPartition C).size, ((D.signedPartition C).piece i).plus (D.j (r i))).re
  have hL : (∑ i, tested D.T D.τ (r i) (D.j (r i))).re =
      ∑ i, (tested D.T D.τ (r i) (D.j (r i))).re :=
    map_sum Complex.reAddGroupHom (fun i ↦ tested D.T D.τ (r i) (D.j (r i))) Finset.univ
  have hR : (∑ i : Fin (D.signedPartition C).size,
      ((D.signedPartition C).piece i).plus (D.j (r i))).re =
      ∑ i : Fin (D.signedPartition C).size, (((D.signedPartition C).piece i).plus (D.j (r i))).re :=
    map_sum Complex.reAddGroupHom (fun i ↦ ((D.signedPartition C).piece i).plus (D.j (r i))) Finset.univ
  rw [hL, hR]
  apply Finset.sum_le_sum
  intro i _
  have hsplit := congrArg Complex.re (D.signedPartition_eq C i (D.j (r i)))
  simp only [Split.signed_apply, Complex.sub_re] at hsplit
  have hm : 0 ≤ (((D.signedPartition C).piece i).minus (D.j (r i))).re :=
    (Complex.le_def.mp (((D.signedPartition C).piece i).minus.map_nonneg
      (map_nonneg D.j (C.projection (enum C i)).nonneg))).1
  change (tested D.T D.τ (r i) (D.j (r i))).re ≤
    (((D.signedPartition C).piece i).plus (D.j (r i))).re
  change _ = (tested D.T D.τ (r i) (D.j (r i))).re at hsplit
  linarith only [hsplit, hm]

/-- One fixed normal coarse functional dominates the transferred
positive ensemble for every geometric refinement. The retained score is
uniformly bounded below, with the explicit GNS transfer error. -/
theorem exists_uniform_tested_ensemble (D : TestData M P)
    {δ ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ r : P.toStarSubalgebra, 0 ≤ r → r ≤ 1 →
      r - algebraMap ℝ P.toStarSubalgebra δ ≤ D.T (D.j r)) :
    ∃ (C : Candidate2Refinement.Partition P.toStarSubalgebra) (θ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
      IsUltraweak M θ ∧ mass θ ≤ ‖D.T‖ ∧
      ∀ F : Candidate2Refinement.Partition P.toStarSubalgebra, Candidate2Refinement.Refines F C →
        ∃ b : F.I → M.toStarSubalgebra →ₚ[ℂ] ℂ,
          Candidate2DominatedGNS.DominatedBy (∑ i, b i) θ ∧
          1 - δ - 2 * Real.sqrt ((‖D.T‖ + ε) * ε) ≤ (∑ i, b i (D.j (F.e i))).re := by
  let : Nonempty (Geo P) := ⟨Candidate2Refinement.Cut.trivial (IsStarProjection.one _)⟩
  obtain ⟨C, hmass, hcoarse⟩ := choose_coarse_and_transfer D.signedPartition D.signedBudget_le hε
  refine ⟨C, (D.signedPartition C).positive, D.positive_normal C, hmass, fun F hF ↦ ?_⟩
  obtain ⟨R⟩ := D.signedRefines hF
  let r := fun i : Fin (D.signedPartition F).size ↦ D.j (F.e (enum F i))
  have hr0 (i : Fin (D.signedPartition F).size) : 0 ≤ r i :=
    map_nonneg D.j (F.projection (enum F i)).nonneg
  have hr1 : ∑ i, r i = 1 := by
    change (∑ i : Fin (Fintype.card F.I), D.j (F.e (enum F i))) = 1
    rw [← map_sum, sum_enum F, map_one]
  obtain ⟨b, hb, _, hscore⟩ := hcoarse F R r hr0 hr1.le
  have hs0 : 1 - δ ≤ (∑ i : Fin (D.signedPartition F).size,
      ((D.signedPartition F).piece i).plus (r i)).re := D.positive_score_floor F hfloor
  have hs : 1 - δ - 2 * Real.sqrt ((‖D.T‖ + ε) * ε) ≤ (∑ i, b i (r i)).re :=
    (sub_le_sub_right hs0 _).trans hscore
  let b' := fun i : F.I ↦ b ((enum F).symm i)
  have hb' : ∑ i, b' i = ∑ k, b k :=
    (Fintype.sum_equiv (enum F) b b' (fun i ↦ by simp only [b', Equiv.symm_apply_apply])).symm
  have hscore' : ∑ i, b' i (D.j (F.e i)) = ∑ k, b k (r k) :=
    (Fintype.sum_equiv (enum F) (fun k ↦ b k (r k)) (fun i ↦ b' i (D.j (F.e i)))
      (fun i ↦ by simp only [b', r, Equiv.symm_apply_apply])).symm
  exact ⟨b', by rw [hb']; exact hb, by rw [hscore']; exact hs⟩

private theorem exists_small_transfer_error (M : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * Real.sqrt ((M + ε) * ε) < c / 2 := by
  let f := fun ε : ℝ ↦ 2 * Real.sqrt ((M + ε) * ε)
  have hf : Continuous f := continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_const.add continuous_id).mul continuous_id))
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) (c / 2) (half_pos hc)
  have hd : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hh := h hd
  simp only [f, Real.dist_eq, mul_zero, Real.sqrt_zero, sub_zero] at hh
  exact ⟨ε / 2, half_pos hε, (le_abs_self _).trans_lt hh⟩

/-- For a strictly positive floor, the same coarse normal functional
retains at least half of that floor on every fine partition. -/
theorem exists_uniform_tested_ensemble_half_floor (D : TestData M P) {δ : ℝ} (hδ : δ < 1)
    (hfloor : ∀ r : P.toStarSubalgebra, 0 ≤ r → r ≤ 1 →
      r - algebraMap ℝ P.toStarSubalgebra δ ≤ D.T (D.j r)) :
    ∃ (C : Candidate2Refinement.Partition P.toStarSubalgebra) (θ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
      IsUltraweak M θ ∧ mass θ ≤ ‖D.T‖ ∧
      ∀ F : Candidate2Refinement.Partition P.toStarSubalgebra, Candidate2Refinement.Refines F C →
        ∃ b : F.I → M.toStarSubalgebra →ₚ[ℂ] ℂ,
          Candidate2DominatedGNS.DominatedBy (∑ i, b i) θ ∧
          (1 - δ) / 2 < (∑ i, b i (D.j (F.e i))).re := by
  obtain ⟨ε, hε, herr⟩ := exists_small_transfer_error ‖D.T‖ (sub_pos.mpr hδ)
  obtain ⟨C, θ, hN, hMass, hR⟩ := exists_uniform_tested_ensemble D hε hfloor
  refine ⟨C, θ, hN, hMass, fun F hF ↦ ?_⟩
  obtain ⟨b, hb, hs⟩ := hR F hF
  exact ⟨b, hb, by linarith only [herr, hs]⟩

end Concrete

end Candidate2FiniteTester
