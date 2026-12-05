import NormalGNSRowTransport
import SpatialCornerCut
import BoundedWOTOperatorNormality

/-!
# Spatial cut amplification preserves bounded weak continuity

Applying a single-axis operator in one coordinate preserves bounded
weak operator continuity. Restricting to the joint support Hilbert
space preserves it again.
-/

noncomputable section

open scoped Classical InnerProductSpace Topology

namespace Candidate2SpatialCornerNormality

open Candidate2Induced Candidate2SpatialCut Candidate2NormalGNSRow

variable {I J H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem block_grid_apply (T : Grid I J H →L[ℂ] Grid I J H)
    (i k : I) (j l : J) (x : H) :
    block T (i,j) (k,l) x = T (anchor k l x) (i,j) := by
  unfold block
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
  apply congrArg (fun v : Grid I J H => T v (i,j))
  ext p
  by_cases hp : p = (k,l)
  · subst p; simp only [anchor, lp.single_apply_self]
  · simp [anchor, hp]

theorem block_onColumns (T : Family I H →L[ℂ] Family I H)
    (i k : I) (j l : J) :
    block (onColumns (I := I) (J := J) (H := H) T) (i,j) (k,l) =
      if j = l then block T i k else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [block_grid_apply]
  have he := congrArg (fun v : Family J H => v j) (row_of_onColumns_anchor T k i l x)
  change onColumns (I := I) (J := J) (H := H) T (anchor k l x) (i,j) =
    lp.single (E := fun _ : J => H) 2 l (block T i k x) j at he
  rw [he]
  by_cases h : j = l
  · subst j; simp
  · simp [h]

theorem block_onRows (T : Family J H →L[ℂ] Family J H)
    (i k : I) (j l : J) :
    block (onRows (I := I) (J := J) (H := H) T) (i,j) (k,l) =
      if i = k then block T j l else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [block_grid_apply]
  have he := congrArg (fun v : Family I H => v i) (column_of_onRows_anchor T k l j x)
  change onRows (I := I) (J := J) (H := H) T (anchor k l x) (i,j) =
    lp.single (E := fun _ : I => H) 2 k (block T j l x) i at he
  rw [he]
  by_cases h : i = k
  · subst i; simp
  · simp [h]

variable {D : Type*} [TopologicalSpace D]

theorem continuous_wot_onColumns (T : D → (Family I H →L[ℂ] Family I H)) (C : ℝ)
    (hb : ∀ d, ‖T d‖ ≤ C)
    (hT : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (T d))) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM
      (onColumns (I := I) (J := J) (H := H) (T d))) := by
  apply continuous_wot_of_continuous_blocks _ C
  · exact fun d => (NonUnitalStarAlgHom.norm_apply_le (onColumns (I := I) (J := J) (H := H))
      (T d)).trans (hb d)
  · rintro ⟨i,j⟩ ⟨k,l⟩ x y
    simp only [block_onColumns]
    by_cases h : j = l
    · simp only [h, ite_true]
      rw [show (fun d => ⟪y, block (T d) i k x⟫_ℂ) =
        (fun d => ⟪lp.single (E := fun _ : I => H) 2 i y, T d (lp.single 2 k x)⟫_ℂ) from
          funext fun d => Candidate2SingleAxisAction.inner_block (T d) i k x y]
      exact ContinuousLinearMapWOT.continuous_inner_apply hT (lp.single 2 k x) (lp.single 2 i y)
    · simp only [h, ite_false, zero_apply, inner_zero_right]
      exact continuous_const

theorem continuous_wot_onRows (T : D → (Family J H →L[ℂ] Family J H)) (C : ℝ)
    (hb : ∀ d, ‖T d‖ ≤ C)
    (hT : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (T d))) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM
      (onRows (I := I) (J := J) (H := H) (T d))) := by
  apply continuous_wot_of_continuous_blocks _ C
  · exact fun d => (NonUnitalStarAlgHom.norm_apply_le (onRows (I := I) (J := J) (H := H))
      (T d)).trans (hb d)
  · rintro ⟨i,j⟩ ⟨k,l⟩ x y
    simp only [block_onRows]
    by_cases h : i = k
    · simp only [h, ite_true]
      rw [show (fun d => ⟪y, block (T d) j l x⟫_ℂ) =
        (fun d => ⟪lp.single (E := fun _ : J => H) 2 j y, T d (lp.single 2 l x)⟫_ℂ) from
          funext fun d => Candidate2SingleAxisAction.inner_block (T d) j l x y]
      exact ContinuousLinearMapWOT.continuous_inner_apply hT (lp.single 2 l x) (lp.single 2 j y)
    · simp only [h, ite_false, zero_apply, inner_zero_right]
      exact continuous_const

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

/-- Passing to the actual joint support does not lose bounded WOT
continuity of the left matrix action. -/
theorem continuous_wot_jointLeft
    (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (hc : ∀ a b i k j l, Commute (block (f a) i k) (block (g b) j l))
    (u : D → A) (C : ℝ)
    (hb : ∀ d, ‖f (u d)‖ ≤ C)
    (hu : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (f (u d)))) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM
      (jointLeft (gridLeft (J := J) f) (gridRight (I := I) g)
        (commute_gridLeft_gridRight f g hc) (u d))) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  exact ContinuousLinearMapWOT.continuous_inner_apply
    (continuous_wot_onColumns (J := J) (fun d => f (u d)) C hb hu) x.val y.val

/-- Passing to the actual joint support also preserves bounded WOT
continuity of the right matrix action. -/
theorem continuous_wot_jointRight
    (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (hc : ∀ a b i k j l, Commute (block (f a) i k) (block (g b) j l))
    (u : D → B) (C : ℝ)
    (hb : ∀ d, ‖g (u d)‖ ≤ C)
    (hu : Continuous (fun d => ContinuousLinearMapWOT.ofCLM (g (u d)))) :
    Continuous (fun d => ContinuousLinearMapWOT.ofCLM
      (jointRight (gridLeft (J := J) f) (gridRight (I := I) g)
        (commute_gridLeft_gridRight f g hc) (u d))) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  exact ContinuousLinearMapWOT.continuous_inner_apply
    (continuous_wot_onRows (I := I) (fun d => g (u d)) C hb hu) x.val y.val

section Scalar

open ExpectationGap.ConcreteVectorState Candidate2BoundedWOTScalar Candidate2BoundedWOTOperator
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every vector coefficient of the actual left action after the joint
support cut is an ultraweakly continuous functional, once the raw
single-axis representation is WOT-continuous on the source unit ball. -/
theorem normal_jointLeft_coefficient (M : VonNeumannAlgebra K)
    (f : M.toStarSubalgebra →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (hc : ∀ a b i k j l, Commute (block (f a) i k) (block (g b) j l))
    (hfbd : ∀ a, ‖f a‖ ≤ ‖a‖)
    (hf : Continuous (fun X : UnitBall M => ContinuousLinearMapWOT.ofCLM (f (wotToNorm M X.val))))
    (x y : SupportSubspace (jointSupport (gridLeft (J := J) f) (gridRight (I := I) g))) :
    Continuous[ultraweakTopology M, inferInstance] (fun X : WOTCarrier M =>
      ⟪y, jointLeft (gridLeft (J := J) f) (gridRight (I := I) g)
        (commute_gridLeft_gridRight f g hc) (wotToNorm M X) x⟫_ℂ) := by
  let F := jointLeft (gridLeft (J := J) f) (gridRight (I := I) g)
    (commute_gridLeft_gridRight f g hc)
  let E := SupportSubspace (jointSupport (gridLeft (J := J) f) (gridRight (I := I) g))
  let Fₗ : M.toStarSubalgebra →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := F
      map_add' := map_add F
      map_smul' := map_smul F }
  have hFn : ∀ a, ‖Fₗ a‖ ≤ 1 * ‖a‖ := by
    intro a
    rw [one_mul]
    let T := onColumns (I := I) (J := J) (H := H) (f a)
    have h : ‖T‖ ≤ ‖a‖ :=
      (NonUnitalStarAlgHom.norm_apply_le (onColumns (I := I) (J := J) (H := H)) _).trans (hfbd a)
    change ‖F a‖ ≤ ‖a‖
    apply (F a).opNorm_le_bound (norm_nonneg a)
    intro x
    exact T.le_of_opNorm_le h x.val
  let FL : M.toStarSubalgebra →L[ℂ] (E →L[ℂ] E) :=
    { toLinearMap := Fₗ
      cont := AddMonoidHomClass.continuous_of_bound Fₗ 1 hFn }
  have hFL : Continuous (fun X : UnitBall M =>
      ContinuousLinearMapWOT.ofCLM (FL (wotToNorm M X.val))) :=
    continuous_wot_jointLeft f g hc (fun X : UnitBall M => wotToNorm M X.val) 1
      (fun X => (hfbd _).trans X.property) hf
  exact continuous_ultraweak_representedCoefficient M FL hFL x y

/-- On a concrete domain of the right action, its vector functionals
are likewise ultraweakly continuous after the joint support cut. -/
theorem normal_jointRight_coefficient (N : VonNeumannAlgebra K)
    (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : N.toStarSubalgebra →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (hc : ∀ a b i k j l, Commute (block (f a) i k) (block (g b) j l))
    (hgbd : ∀ a, ‖g a‖ ≤ ‖a‖)
    (hg : Continuous (fun X : UnitBall N => ContinuousLinearMapWOT.ofCLM (g (wotToNorm N X.val))))
    (x y : SupportSubspace (jointSupport (gridLeft (J := J) f) (gridRight (I := I) g))) :
    Continuous[ultraweakTopology N, inferInstance] (fun X : WOTCarrier N =>
      ⟪y, jointRight (gridLeft (J := J) f) (gridRight (I := I) g)
        (commute_gridLeft_gridRight f g hc) (wotToNorm N X) x⟫_ℂ) := by
  let G := jointRight (gridLeft (J := J) f) (gridRight (I := I) g)
    (commute_gridLeft_gridRight f g hc)
  let E := SupportSubspace (jointSupport (gridLeft (J := J) f) (gridRight (I := I) g))
  let Gₗ : N.toStarSubalgebra →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := G
      map_add' := map_add G
      map_smul' := map_smul G }
  have hGn : ∀ a, ‖Gₗ a‖ ≤ 1 * ‖a‖ := by
    intro a
    rw [one_mul]
    let T := onRows (I := I) (J := J) (H := H) (g a)
    have h : ‖T‖ ≤ ‖a‖ :=
      (NonUnitalStarAlgHom.norm_apply_le (onRows (I := I) (J := J) (H := H)) _).trans (hgbd a)
    change ‖G a‖ ≤ ‖a‖
    apply (G a).opNorm_le_bound (norm_nonneg a)
    intro x
    exact T.le_of_opNorm_le h x.val
  let Rclm : N.toStarSubalgebra →L[ℂ] (E →L[ℂ] E) :=
    { toLinearMap := Gₗ
      cont := AddMonoidHomClass.continuous_of_bound Gₗ 1 hGn }
  have hGL : Continuous (fun X : UnitBall N =>
      ContinuousLinearMapWOT.ofCLM (Rclm (wotToNorm N X.val))) :=
    continuous_wot_jointRight f g hc (fun X : UnitBall N => wotToNorm N X.val) 1
      (fun X => (hgbd _).trans X.property) hg
  exact continuous_ultraweak_representedCoefficient N Rclm hGL x y

end Scalar

end Candidate2SpatialCornerNormality

#print axioms Candidate2SpatialCornerNormality.block_onColumns
#print axioms Candidate2SpatialCornerNormality.block_onRows
#print axioms Candidate2SpatialCornerNormality.continuous_wot_onColumns
#print axioms Candidate2SpatialCornerNormality.continuous_wot_onRows
#print axioms Candidate2SpatialCornerNormality.continuous_wot_jointLeft
#print axioms Candidate2SpatialCornerNormality.continuous_wot_jointRight
#print axioms Candidate2SpatialCornerNormality.normal_jointLeft_coefficient
#print axioms Candidate2SpatialCornerNormality.normal_jointRight_coefficient
