import CentralSupportSOT
import ConcreteCornerAlgebra
import ConcretePartialIsometryRow

/-!
# A full central-support row with a fixed anchor

Start the maximal mutually orthogonal cover with the support projection
itself. Taking adjoints and restricting to its range then yields the
orthogonal partial-isometry row used for spatial induction.
-/

noncomputable section

open Set Filter
open scoped Classical InnerProductSpace Topology

namespace Candidate2AnchoredCentralRow

open ExpectationGap.CentralSupport Candidate2AlgebraCorner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A full cover of the central support which includes the given
nonzero projection itself, not merely an unspecified orthogonal family. -/
theorem exists_anchored_cover (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ C : Set (H →L[ℂ] H), p ∈ C ∧
      (∀ w ∈ C, w ∈ M ∧ w ≠ 0 ∧ w * star w * w = w ∧ p * w = w ∧ w * carrier M p = w) ∧
      C.Pairwise (fun v w => (star v * v) * (star w * w) = 0) ∧
      coverProjection C = carrier M p := by
  let z := carrier M p
  have hz : IsStarProjection z := carrier_projection M p
  let R (v w : H →L[ℂ] H) : Prop := (star v * v) * (star w * w) = 0
  let allowed : Set (H →L[ℂ] H) :=
    {w | w ∈ M ∧ w ≠ 0 ∧ w * star w * w = w ∧ p * w = w ∧ w * z = w ∧
      (p ≠ w → R p w ∧ R w p)}
  obtain ⟨C, hC, horth, hmax⟩ := exists_maximal_pairwise allowed R
  have hpz : p * z = p := by
    simpa only [z, star_mul, hp.isSelfAdjoint.star_eq, hz.isSelfAdjoint.star_eq] using
      congrArg star (carrier_mul_self M p)
  have hp_mem : p ∈ allowed := by
    refine ⟨hpM, hp0, ?_, hp.isIdempotentElem.eq, hpz, fun h => (h rfl).elim⟩
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
  have hpc : p ∈ C := hmax p hp_mem (fun w hw hne => (hC hw).2.2.2.2.2 hne)
  refine ⟨C, hpc, fun w hw => ⟨(hC hw).1, (hC hw).2.1, (hC hw).2.2.1,
    (hC hw).2.2.2.1, (hC hw).2.2.2.2.1⟩, horth, ?_⟩
  change coverProjection C = z
  by_contra hn
  let s := coverProjection C
  have hs : IsStarProjection s := coverProjection_projection C
  have hzs : z * s = s := carrier_mul_coverProjection hz (fun _ hw => (hC hw).2.2.2.2.1)
  have hsz : s * z = s := by
    simpa only [star_mul, hz.isSelfAdjoint.star_eq, hs.isSelfAdjoint.star_eq] using congrArg star hzs
  let r := z - s
  have hr : IsStarProjection r := hs.sub_of_mul_eq_left hz hsz
  have hrM : r ∈ M := sub_mem (carrier_mem_central M hpM).1 (coverProjection_mem M (fun _ hw => (hC hw).1))
  have hrz : r * z = r := by dsimp [r]; rw [sub_mul, hz.isIdempotentElem.eq, hsz]
  have hrs : r * s = 0 := by dsimp [r]; rw [sub_mul, hzs, hs.isIdempotentElem.eq, sub_self]
  have hr0 : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hnonzero : r * carrier M p ≠ 0 := by change r * z ≠ 0; rwa [hrz]
  obtain ⟨v, hvM, hv0, hvp, hvf, hvr⟩ :=
    cornerWitness M hpM hp r hrM hr
      (exists_nonzero_corner M hp.isSelfAdjoint hr.isSelfAdjoint hnonzero)
  have hvz : v * z = v := by
    calc
      v * z = (v * r) * z := congrArg (· * z) hvr.symm
      _ = v := by rw [mul_assoc, hrz, hvr]
  have hvw0 (w : H →L[ℂ] H) (hw : w ∈ C) : v * (star w * w) = 0 := by
    have hsfix : s * (star w * w) = star w * w := coverProjection_mul_initial hw
    have hrf : r * (star w * w) = 0 := by
      calc
        r * (star w * w) = r * (s * (star w * w)) := congrArg (r * ·) hsfix.symm
        _ = 0 := by rw [← mul_assoc, hrs, zero_mul]
    calc
      v * (star w * w) = (v * r) * (star w * w) := congrArg (· * (star w * w)) hvr.symm
      _ = 0 := by rw [mul_assoc, hrf, mul_zero]
  have hcompatible w (hw : w ∈ C) : R v w ∧ R w v := by
    have he : (star v * v) * (star w * w) = 0 := by rw [mul_assoc, hvw0 w hw, mul_zero]
    exact ⟨he, by simpa only [star_mul, star_star, star_zero] using congrArg star he⟩
  have hvC : v ∈ C :=
    hmax v ⟨hvM, hv0, hvp, hvf, hvz, fun _ => (hcompatible p hpc).symm⟩
      (fun w hw _ => hcompatible w hw)
  have he : v * (star v * v) = v := (mul_assoc _ _ _).symm.trans hvp
  exact hv0 (he.symm.trans (hvw0 v hvC))

section Row

variable (M : VonNeumannAlgebra H) (p : M.toStarSubalgebra) (hp : IsStarProjection p)

local notation "D" => definingProjection M p hp

/-- The adjoint of one cover isometry, with input restricted to the
Hilbert space of the support projection. -/
def rowColumn (w : H →L[ℂ] H) : (D).space →L[ℂ] H :=
  (star w).comp (includeRange D)

theorem rowColumn_adjoint (w : H →L[ℂ] H) :
    (rowColumn M p hp w).adjoint = (toRange D).comp w := by
  rw [rowColumn, ContinuousLinearMap.adjoint_comp, ← toRange_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem rowColumn_mul_adjoint {w : H →L[ℂ] H} (hw : (p.val : H →L[ℂ] H) * w = w) :
    (rowColumn M p hp w).comp (rowColumn M p hp w).adjoint = star w * w := by
  rw [rowColumn_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  change (star w) (p.val (w x)) = (star w) (w x)
  exact congrArg (fun ξ => (star w : H →L[ℂ] H) ξ)
    (congrArg (fun op : H →L[ℂ] H => op x) hw)

private theorem norm_partial_le {w : H →L[ℂ] H} (hw : w * star w * w = w) : ‖w‖ ≤ 1 := by
  have hP : IsStarProjection (star w * w) := by
    constructor
    · change (star w * w) * (star w * w) = star w * w
      calc
        _ = star w * (w * star w * w) := by simp only [mul_assoc]
        _ = _ := by rw [hw]
    · change star (star w * w) = star w * w
      rw [star_mul, star_star]
  have h := hP.norm_le
  rw [CStarRing.norm_star_mul_self, ← pow_two] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h)

theorem norm_rowColumn_le {w : H →L[ℂ] H} (hw : w * star w * w = w) :
    ‖rowColumn M p hp w‖ ≤ 1 := by
  apply (rowColumn M p hp w).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  change ‖(star w) (x : H)‖ ≤ ‖(x : H)‖
  have h : ‖star w‖ ≤ 1 := by rw [norm_star]; exact norm_partial_le hw
  simpa only [one_mul] using (star w).le_of_opNorm_le h (x : H)

theorem rowColumn_orthogonal {v w : H →L[ℂ] H}
    (hv : v * star v * v = v) (hw : w * star w * w = w)
    (h : (star v * v) * (star w * w) = 0) :
    (rowColumn M p hp v).adjoint.comp (rowColumn M p hp w) = 0 := by
  have hv' : v * (star v * v) = v := (mul_assoc _ _ _).symm.trans hv
  have hw' : (star w * w) * star w = star w := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star hw
  have hz : v * star w = 0 := calc
    _ = (v * (star v * v)) * ((star w * w) * star w) := by rw [hv', hw']
    _ = v * ((star v * v) * (star w * w)) * star w := by simp only [mul_assoc]
    _ = _ := by rw [h, mul_zero, zero_mul]
  rw [rowColumn_adjoint, rowColumn]
  apply ContinuousLinearMap.ext
  intro ξ
  change toRange D ((v * star w) (ξ : H)) = 0
  rw [hz, zero_apply, map_zero]

theorem rowColumn_anchor :
    rowColumn M p hp p.val = includeRange D := by
  apply ContinuousLinearMap.ext
  intro x
  change (star p.val) (x : H) = (x : H)
  have hpp : IsStarProjection (p.val : H →L[ℂ] H) := hp.map M.toStarSubalgebra.subtype
  rw [hpp.isSelfAdjoint.star_eq]
  exact (D).apply_of_range x

/-- The source entry is literally compression of the corresponding
ambient product, hence lies in the concrete corner whenever the
ambient row and the operator belong to the von Neumann algebra. -/
theorem row_entry_eq_compression (v w X : M.toStarSubalgebra) :
    (rowColumn M p hp v.val).adjoint.comp (X.val.comp (rowColumn M p hp w.val)) =
      (compression M p hp (v * X * star w)).val := by
  rw [rowColumn_adjoint]
  rfl

/-- A concrete row with full strong sum and a designated anchor. The
matrix entries are represented in the actual support corner. -/
theorem exists_anchored_row (hp0 : p.val ≠ 0) :
    ∃ C : Set (H →L[ℂ] H), ∃ i₀ : C,
      i₀.val = p.val ∧
      (∀ i : C, i.val ∈ M) ∧
      (∀ i : C, (carrier M p.val).comp (rowColumn M p hp i.val) = rowColumn M p hp i.val) ∧
      (∀ i : C, ‖rowColumn M p hp i.val‖ ≤ 1) ∧
      (∀ i j : C, i ≠ j →
        (rowColumn M p hp i.val).adjoint.comp (rowColumn M p hp j.val) = 0) ∧
      (∀ x : H, HasSum (fun i : C => rowColumn M p hp i.val
        ((rowColumn M p hp i.val).adjoint x)) (carrier M p.val x)) ∧
      rowColumn M p hp i₀.val = includeRange D ∧
      (∀ (X : M.toStarSubalgebra) (i j : C),
        Candidate2PartialRow.entry (fun k : C => rowColumn M p hp k.val) X.val i j ∈
          corner M p hp) := by
  obtain ⟨C, hpC, hw, horth, hcov⟩ :=
    exists_anchored_cover M p.property (hp.map M.toStarSubalgebra.subtype) hp0
  have hcube (v : H →L[ℂ] H) (hv : v ∈ C) : v * star v * v = v := (hw v hv).2.2.1
  refine ⟨C, ⟨p.val, hpC⟩, rfl, (fun i => (hw i.val i.property).1), ?_,
    (fun i => norm_rowColumn_le M p hp (hcube i.val i.property)), ?_, ?_,
      rowColumn_anchor M p hp, ?_⟩
  · intro i
    have hi : carrier M p.val * star i.val = star i.val := by
      have hz := carrier_projection M p.val
      simpa only [star_mul, hz.isSelfAdjoint.star_eq] using
        congrArg star (hw i.val i.property).2.2.2.2
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun A : H →L[ℂ] H => A x.val) hi
  · intro i j hij
    exact rowColumn_orthogonal M p hp (hcube i.val i.property) (hcube j.val j.property)
      (horth i.property j.property (fun h => hij (Subtype.ext h)))
  · intro x
    have hlim := finiteSupport_tendsto_apply hcube horth x
    rw [hcov] at hlim
    have he (i : C) : rowColumn M p hp i.val ((rowColumn M p hp i.val).adjoint x) =
        (star i.val * i.val) x :=
      congrArg (fun T : H →L[ℂ] H => T x)
        (rowColumn_mul_adjoint M p hp (hw i.val i.property).2.2.2.1)
    simpa only [HasSum, SummationFilter.unconditional_filter, he, finiteSupport, sum_apply] using hlim
  · intro X i j
    let V : M.toStarSubalgebra := ⟨i.val, (hw i.val i.property).1⟩
    let W : M.toStarSubalgebra := ⟨j.val, (hw j.val j.property).1⟩
    have hentry : Candidate2PartialRow.entry (fun k : C => rowColumn M p hp k.val) X.val i j =
        (compression M p hp (V * X * star W)).val := by
      exact row_entry_eq_compression M p hp V W X
    rw [hentry]
    exact (compression M p hp (V * X * star W)).property

end Row

end Candidate2AnchoredCentralRow

#print axioms Candidate2AnchoredCentralRow.exists_anchored_cover
#print axioms Candidate2AnchoredCentralRow.rowColumn_adjoint
#print axioms Candidate2AnchoredCentralRow.rowColumn_mul_adjoint
#print axioms Candidate2AnchoredCentralRow.norm_rowColumn_le
#print axioms Candidate2AnchoredCentralRow.rowColumn_orthogonal
#print axioms Candidate2AnchoredCentralRow.rowColumn_anchor
#print axioms Candidate2AnchoredCentralRow.row_entry_eq_compression
#print axioms Candidate2AnchoredCentralRow.exists_anchored_row
