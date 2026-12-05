import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Arbitrary-index Hilbert arrays and the corner anchor

The support-corner induction uses square-summable arrays on I×J. A left
action moves only the first index, and a right action only the second.
The anchor calculation uses summability, not a countability assumption.

The input operators for the two coordinate actions are already bounded on the
single-axis Hilbert sums. The construction of these operators from a
partial-isometry row, the support cut, and normality are separate obligations.
-/

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace Candidate2Induced

variable {I J : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Square-summable grids, with the canonical Hilbert norm. -/
abbrev Grid (I J H : Type*) [NormedAddCommGroup H] := lp (fun _ : I × J => H) 2

/-- The anchor vector supported at just one entry. -/
def anchor (i : I) (j : J) (Ω : H) : Grid I J H := by
  classical
  exact lp.single 2 (i,j) Ω

omit [InnerProductSpace ℂ H] in
theorem norm_anchor (i : I) (j : J) (Ω : H) :
    ‖anchor i j Ω‖ = ‖Ω‖ := by
  classical
  exact lp.norm_single (p := 2) (E := fun _ : I × J => H) (by norm_num) (i,j) Ω

/-- If x is supported on one column and y on one row, their pairing
is exactly the pairing at the intersection entry. -/
theorem inner_of_column_row (i : I) (j : J) (x y : Grid I J H)
    (hx : ∀ a : I × J, a.2 ≠ j → x a = 0)
    (hy : ∀ a : I × J, a.1 ≠ i → y a = 0) :
    ⟪x,y⟫_ℂ = ⟪x (i,j), y (i,j)⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  refine tsum_eq_single (i,j) ?_
  rintro ⟨k,l⟩ hne
  by_cases h : l = j
  · have hk : k ≠ i := fun hn => hne (Prod.ext hn h)
    rw [hy _ hk, inner_zero_right]
  · rw [hx _ h, inner_zero_left]

variable [CompleteSpace H]

/-- For any commuting orthogonal projections, the joint diagonal
norm square is their mixed real coefficient. -/
theorem norm_sq_of_joint_projections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L R : E →L[ℂ] E} (hL : IsStarProjection L) (hR : IsStarProjection R)
    (hLR : Commute L R) (v : E) :
    ‖L (R v)‖ ^ 2 = (⟪L v,R v⟫_ℂ).re := by
  let P := L * R
  have hp : IsStarProjection P := hL.mul hR hLR
  have hself : P.adjoint = P := by rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq]
  have hproj : P (P v) = P v := congrArg (fun A : E →L[ℂ] E => A v) hp.isIdempotentElem.eq
  have h : ⟪P v,P v⟫_ℂ = ⟪L v,R v⟫_ℂ := calc
    _ = ⟪v,P.adjoint (P v)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right P v (P v)).symm
    _ = ⟪v,L (R v)⟫_ℂ := by rw [hself, hproj]; rfl
    _ = _ := by
      have hl : L.adjoint = L := by rw [← ContinuousLinearMap.star_eq_adjoint, hL.isSelfAdjoint.star_eq]
      simpa only [hl] using (ContinuousLinearMap.adjoint_inner_right L v (R v))
  change ‖P v‖ ^ 2 = _
  calc
    _ = (⟪P v,P v⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (P v)).symm
    _ = _ := congrArg Complex.re h

/-- Exact anchor formula for the induced corner: under the two certified
anchored coordinate actions, the joint norm square is the corresponding
corner coefficient. This isolates the identity used in the pinch step. -/
theorem induced_anchor_coefficient (i : I) (j : J) (Ω : H)
    {L R : Grid I J H →L[ℂ] Grid I J H}
    (hL : IsStarProjection L) (hR : IsStarProjection R) (hLR : Commute L R)
    (hcol : ∀ a : I × J, a.2 ≠ j → L (anchor i j Ω) a = 0)
    (hrow : ∀ a : I × J, a.1 ≠ i → R (anchor i j Ω) a = 0)
    (A B : H →L[ℂ] H)
    (hA : L (anchor i j Ω) (i,j) = A Ω)
    (hB : R (anchor i j Ω) (i,j) = B Ω) :
    ‖L (R (anchor i j Ω))‖ ^ 2 = (⟪A Ω,B Ω⟫_ℂ).re := by
  rw [norm_sq_of_joint_projections hL hR hLR,
    inner_of_column_row i j _ _ hcol hrow, hA, hB]

end Candidate2Induced

#print axioms Candidate2Induced.norm_anchor
#print axioms Candidate2Induced.inner_of_column_row
#print axioms Candidate2Induced.norm_sq_of_joint_projections
#print axioms Candidate2Induced.induced_anchor_coefficient
 
namespace Candidate2Induced

variable {I J E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An arbitrary-index square-summable family. -/
abbrev Family (I E : Type*) [NormedAddCommGroup E] := lp (fun _ : I => E) 2

private theorem memℓp_two_iff {I E : Type*} [NormedAddCommGroup E] {f : I → E} :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ (2 : ℕ)) := by
  simpa [Real.rpow_natCast] using
    (memℓp_gen_iff (f := f) (p := 2) (by norm_num))

private theorem norm_sq_family {I E : Type*} [NormedAddCommGroup E] (f : Family I E) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ (2 : ℕ) := by
  simpa [Real.rpow_natCast] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f)

/-- Regard a grid as a square-summable family of rows, with index J inside. -/
def splitRows (x : Grid I J E) : Family I (Family J E) := by
  have hs := (summable_prod_of_nonneg (f := fun ij : I × J => ‖x ij‖ ^ (2 : ℕ))
      (fun _ => sq_nonneg _)).mp (memℓp_two_iff.mp x.property)
  let row (i : I) : Family J E := ⟨fun j => x (i,j), memℓp_two_iff.mpr (hs.1 i)⟩
  refine ⟨row, memℓp_two_iff.mpr ?_⟩
  simpa only [norm_sq_family] using hs.2

/-- Flatten a family of rows, with no restriction on the two index types. -/
def joinRows (x : Family I (Family J E)) : Grid I J E := by
  let v : I × J → E := fun ij => x ij.1 ij.2
  refine ⟨v, memℓp_two_iff.mpr ?_⟩
  refine (summable_prod_of_nonneg (f := fun ij => ‖v ij‖ ^ (2 : ℕ))
    (fun _ => sq_nonneg _)).mpr ⟨fun i => memℓp_two_iff.mp (x i).property, ?_⟩
  have hs := memℓp_two_iff.mp x.property
  convert hs using 1
  funext i
  exact (norm_sq_family (x i)).symm

omit [NormedSpace ℂ E] in
@[simp] theorem splitRows_apply (x : Grid I J E) (i : I) (j : J) :
    splitRows x i j = x (i,j) := rfl

omit [NormedSpace ℂ E] in
@[simp] theorem joinRows_apply (x : Family I (Family J E)) (i : I) (j : J) :
    joinRows x (i,j) = x i j := rfl

/-- Tensor-shaped regrouping of arbitrary Hilbert sums is an isometry,
proved using Tonelli for nonnegative norm squares. -/
def rowEquiv : Grid I J E ≃ₗᵢ[ℂ] Family I (Family J E) where
  toFun := splitRows
  invFun := joinRows
  left_inv x := by ext ⟨i,j⟩; rfl
  right_inv x := by ext i j; rfl
  map_add' x y := by ext i j; rfl
  map_smul' c x := by ext i j; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hs := memℓp_two_iff.mp x.property
    rw [norm_sq_family, norm_sq_family, Summable.tsum_prod hs]
    apply tsum_congr
    intro i
    exact norm_sq_family (splitRows x i)

/-- Permute the index set of an arbitrary square-summable family. -/
def familyReindex (e : I ≃ J) : Family I E ≃ₗᵢ[ℂ] Family J E where
  toFun x := ⟨fun j => x (e.symm j), memℓp_two_iff.mpr
    (e.symm.summable_iff.mpr (memℓp_two_iff.mp x.property))⟩
  invFun y := ⟨fun i => y (e i), memℓp_two_iff.mpr
    (e.summable_iff.mpr (memℓp_two_iff.mp y.property))⟩
  left_inv x := by
    ext i
    change x (e.symm (e i)) = x i
    rw [e.symm_apply_apply]
  right_inv y := by
    ext j
    change y (e (e.symm j)) = y j
    rw [e.apply_symm_apply]
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_family, norm_sq_family]
    exact e.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ℕ))

/-- Same regrouping into columns. -/
def columnEquiv : Grid I J E ≃ₗᵢ[ℂ] Family J (Family I E) :=
  (familyReindex (Equiv.prodComm I J)).trans rowEquiv

end Candidate2Induced

#print axioms Candidate2Induced.rowEquiv
#print axioms Candidate2Induced.familyReindex
#print axioms Candidate2Induced.columnEquiv

namespace Candidate2Induced

variable {I J E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_sq_coordinate_map_le (A : E →L[ℂ] E) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

/-- Copy the same bounded operator into each summand of an arbitrary Hilbert sum. -/
def diagonalLift (A : E →L[ℂ] E) : Family I E →L[ℂ] Family I E := by
  let F : Family I E →ₗ[ℂ] Family I E :=
    { toFun := fun x => ⟨fun i => A (x i), memℓp_two_iff.mpr <|
        (((memℓp_two_iff.mp x.property).mul_left (‖A‖ ^ 2))).of_norm_bounded
          (fun i => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact norm_sq_coordinate_map_le A (x i))⟩
      map_add' := fun x y => by ext i; exact map_add A _ _
      map_smul' := fun c x => by ext i; exact map_smul A _ _ }
  refine F.mkContinuous ‖A‖ fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_family, mul_pow, norm_sq_family]
  have hsum := memℓp_two_iff.mp (F x).property
  rw [← tsum_mul_left]
  exact hsum.tsum_le_tsum (fun i => norm_sq_coordinate_map_le A (x i))
    ((memℓp_two_iff.mp x.property).mul_left _)

@[simp] theorem diagonalLift_apply (A : E →L[ℂ] E) (x : Family I E) (i : I) :
    diagonalLift A x i = A (x i) := rfl

@[simp] theorem diagonalLift_one :
    diagonalLift (I := I) (1 : E →L[ℂ] E) = 1 := by ext x i; rfl

@[simp] theorem diagonalLift_mul (A B : E →L[ℂ] E) :
    diagonalLift (I := I) (A * B) = diagonalLift A * diagonalLift B := by ext x i; rfl

end Candidate2Induced

#print axioms Candidate2Induced.diagonalLift
#print axioms Candidate2Induced.diagonalLift_mul

namespace Candidate2Induced

open scoped Classical ENNReal

variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded matrix entry, obtained from the coordinate injection and projection. -/
def block (A : Family I H →L[ℂ] Family I H) (i k : I) : H →L[ℂ] H :=
  (lp.evalCLM ℂ (fun _ : I => H) 2 i).comp
    (A.comp (lp.singleContinuousLinearMap ℂ (fun _ : I => H) 2 k))

/-- Unital star representation by putting the same bounded operator on
each summand. No finite-support or finite-dimensional restriction. -/
def diagonalRepresentation : (H →L[ℂ] H) →⋆ₐ[ℂ] (Family I H →L[ℂ] Family I H) where
  toFun := diagonalLift
  map_one' := diagonalLift_one
  map_mul' := diagonalLift_mul
  map_zero' := by ext x i; rfl
  map_add' := fun _ _ => by ext x i; rfl
  commutes' := by intro c; ext x i; rfl
  map_star' := fun A => by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun i => ContinuousLinearMap.adjoint_inner_right A (x i) (y i)

/-- Apply a bounded operator in the J-direction on every row. -/
def onRows : (Family J H →L[ℂ] Family J H) →⋆ₐ[ℂ] (Grid I J H →L[ℂ] Grid I J H) :=
  (rowEquiv.symm.conjStarAlgEquiv : _ ≃⋆ₐ[ℂ] _).toStarAlgHom.comp diagonalRepresentation

/-- Apply a bounded operator in the I-direction on every column. -/
def onColumns : (Family I H →L[ℂ] Family I H) →⋆ₐ[ℂ] (Grid I J H →L[ℂ] Grid I J H) :=
  (columnEquiv.symm.conjStarAlgEquiv : _ ≃⋆ₐ[ℂ] _).toStarAlgHom.comp diagonalRepresentation

theorem onRows_apply (B : Family J H →L[ℂ] Family J H) (x : Grid I J H) (i : I) (j : J) :
    onRows (I := I) (J := J) (H := H) B x (i,j) = B (rowEquiv x i) j := rfl

theorem onColumns_apply (A : Family I H →L[ℂ] Family I H) (x : Grid I J H) (i : I) (j : J) :
    onColumns (I := I) (J := J) (H := H) A x (i,j) = A (columnEquiv x j) i := rfl

omit [CompleteSpace H] in
private theorem row_anchor_self (i : I) (j : J) (v : H) :
    rowEquiv (anchor i j v) i = lp.single 2 j v := by
  classical
  ext l
  change anchor i j v (i,l) = _
  by_cases h : l = j
  · subst l; simp [anchor]
  · rw [lp.single_apply_ne _ _ _ h]
    exact lp.single_apply_ne _ _ _ (fun e => h (congrArg Prod.snd e))

omit [CompleteSpace H] in
private theorem row_anchor_ne (i k : I) (j : J) (v : H) (h : k ≠ i) :
    rowEquiv (anchor i j v) k = 0 := by
  classical
  ext l
  change anchor i j v (k,l) = 0
  exact lp.single_apply_ne _ _ _ (fun e => h (congrArg Prod.fst e))

omit [CompleteSpace H] in
private theorem column_anchor_self (i : I) (j : J) (v : H) :
    columnEquiv (anchor i j v) j = lp.single 2 i v := by
  classical
  ext k
  change anchor i j v (k,j) = _
  by_cases h : k = i
  · subst k; simp [anchor]
  · rw [lp.single_apply_ne _ _ _ h]
    exact lp.single_apply_ne _ _ _ (fun e => h (congrArg Prod.fst e))

omit [CompleteSpace H] in
private theorem column_anchor_ne (i : I) (j l : J) (v : H) (h : l ≠ j) :
    columnEquiv (anchor i j v) l = 0 := by
  classical
  ext k
  change anchor i j v (k,l) = 0
  exact lp.single_apply_ne _ _ _ (fun e => h (congrArg Prod.snd e))

theorem onRows_anchor_supported (B : Family J H →L[ℂ] Family J H)
    (i : I) (j : J) (v : H) (p : I × J) (hp : p.1 ≠ i) :
    onRows (I := I) (J := J) (H := H) B (anchor i j v) p = 0 := by
  rcases p with ⟨k,l⟩
  rw [onRows_apply, row_anchor_ne i k j v hp, map_zero]
  rfl

theorem onColumns_anchor_supported (A : Family I H →L[ℂ] Family I H)
    (i : I) (j : J) (v : H) (p : I × J) (hp : p.2 ≠ j) :
    onColumns (I := I) (J := J) (H := H) A (anchor i j v) p = 0 := by
  rcases p with ⟨k,l⟩
  rw [onColumns_apply, column_anchor_ne i j l v hp, map_zero]
  rfl

theorem column_of_onRows_anchor (B : Family J H →L[ℂ] Family J H)
    (i : I) (j l : J) (v : H) :
    columnEquiv (onRows (I := I) (J := J) (H := H) B (anchor i j v)) l = lp.single 2 i (block B l j v) := by
  classical
  ext k
  change onRows (I := I) (J := J) (H := H) B (anchor i j v) (k,l) = _
  by_cases h : k = i
  · subst k
    rw [onRows_apply, row_anchor_self, lp.single_apply_self]
    rfl
  · rw [lp.single_apply_ne _ _ _ h]
    exact onRows_anchor_supported B i j v (k,l) h

theorem row_of_onColumns_anchor (A : Family I H →L[ℂ] Family I H)
    (i k : I) (j : J) (v : H) :
    rowEquiv (onColumns (I := I) (J := J) (H := H) A (anchor i j v)) k = lp.single 2 j (block A k i v) := by
  classical
  ext l
  change onColumns (I := I) (J := J) (H := H) A (anchor i j v) (k,l) = _
  by_cases h : l = j
  · subst l
    rw [onColumns_apply, column_anchor_self, lp.single_apply_self]
    rfl
  · rw [lp.single_apply_ne _ _ _ h]
    exact onColumns_anchor_supported A i j v (k,l) h

/-- The two arbitrary-index amplification actions commute if their
individual bounded matrix entries commute. It suffices to test a joint
singleton: its output is the product of a left and a right block. -/
theorem commute_onColumns_onRows (A : Family I H →L[ℂ] Family I H)
    (B : Family J H →L[ℂ] Family J H)
    (hc : ∀ i k j l, Commute (block A i k) (block B j l)) :
    Commute (onColumns (I := I) (J := J) (H := H) A : Grid I J H →L[ℂ] Grid I J H) (onRows (I := I) (J := J) (H := H) B) := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rintro ⟨i,j⟩
  apply ContinuousLinearMap.ext
  intro v
  ext ⟨k,l⟩
  change onColumns (I := I) (J := J) (H := H) A (onRows (I := I) (J := J) (H := H) B (anchor i j v)) (k,l) =
    onRows (I := I) (J := J) (H := H) B (onColumns (I := I) (J := J) (H := H) A (anchor i j v)) (k,l)
  rw [onColumns_apply, onRows_apply, column_of_onRows_anchor, row_of_onColumns_anchor]
  exact congrArg (fun T : H →L[ℂ] H => T v) (hc k i l j).eq

/-- The induced norm square for commuting matrix projections is precisely
the real pairing of their two anchored diagonal blocks. In the support
corner, these two blocks are the left action of sps and its modular right
action, so the right side is the already checked Tomita pairing. -/
theorem norm_sq_induced_matrix_anchor (A : Family I H →L[ℂ] Family I H)
    (B : Family J H →L[ℂ] Family J H)
    (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hc : ∀ i k j l, Commute (block A i k) (block B j l))
    (i : I) (j : J) (Ω : H) :
    ‖onColumns (I := I) (J := J) (H := H) A (onRows (I := I) (J := J) (H := H) B (anchor i j Ω))‖ ^ 2 =
      (⟪block A i i Ω,block B j j Ω⟫_ℂ).re := by
  refine induced_anchor_coefficient i j Ω ?_ ?_ (commute_onColumns_onRows A B hc)
    (onColumns_anchor_supported A i j Ω) (onRows_anchor_supported B i j Ω)
    (block A i i) (block B j j) ?_ ?_
  · exact hA.map (onColumns (I := I) (J := J) (H := H))
  · exact hB.map (onRows (I := I) (J := J) (H := H))
  · rw [onColumns_apply, column_anchor_self]
    rfl
  · rw [onRows_apply, row_anchor_self]
    rfl

end Candidate2Induced

#print axioms Candidate2Induced.diagonalRepresentation
#print axioms Candidate2Induced.onRows
#print axioms Candidate2Induced.onColumns
#print axioms Candidate2Induced.commute_onColumns_onRows
#print axioms Candidate2Induced.norm_sq_induced_matrix_anchor
