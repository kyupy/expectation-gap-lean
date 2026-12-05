import SpatialOppositeAction

/-!
# Diagonal supports and the modular anchor after the joint spatial cut

A diagonal unit with no off-diagonal entries is the varying diagonal
of its actual projection blocks. The opposite matrix action has the
same property, with its projections conjugated by the antiunitary.
The resulting cut carries commuting unital left/right representations
and the actual anchor has the desired modular pairing.
-/

noncomputable section

open scoped Classical InnerProductSpace

namespace Candidate2SpatialModularPair

open Candidate2Induced Candidate2SingleAxisAction Candidate2SpatialCut Candidate2SpatialRight

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem apply_single_of_offDiagonal (T : Family I H →L[ℂ] Family I H)
    (h : ∀ i j, i ≠ j → block T i j = 0) (i : I) (x : H) :
    T (lp.single 2 i x) = lp.single 2 i (block T i i x) := by
  ext j
  by_cases hj : j = i
  · subst j
    rw [lp.single_apply_self]
    rfl
  · rw [lp.single_apply_ne _ _ _ hj]
    change block T j i x = 0
    rw [h j i hj, zero_apply]

/-- A diagonal entry of a diagonal orthogonal projection is itself
an orthogonal projection on the base Hilbert space. -/
theorem isStarProjection_diagonal_block
    (T : Family I H →L[ℂ] Family I H) (hT : IsStarProjection T)
    (h : ∀ i j, i ≠ j → block T i j = 0) (i : I) :
    IsStarProjection (block T i i) := by
  constructor
  · change block T i i * block T i i = block T i i
    apply ContinuousLinearMap.ext
    intro ξ
    have he := congrArg (fun U : Family I H →L[ℂ] Family I H =>
      U (lp.single 2 i ξ) i) hT.isIdempotentElem.eq
    change T (T (lp.single 2 i ξ)) i = T (lp.single 2 i ξ) i at he
    rw [apply_single_of_offDiagonal T h, lp.single_apply_self] at he
    exact he
  · change star (block T i i) = block T i i
    rw [← block_star, hT.isSelfAdjoint.star_eq]

/-- Identify the actual operator with the varying diagonal projections
on its blocks. The formula needs no chosen coordinate basis of H. -/
theorem diagonal_eq_of_offDiagonal (T : Family I H →L[ℂ] Family I H)
    (hT : IsStarProjection T) (h : ∀ i j, i ≠ j → block T i j = 0) :
    T = diagonalProjection (fun i => block T i i) (isStarProjection_diagonal_block T hT h) := by
  apply eq_diagonalProjection_of_blocks
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, h i j hij]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

theorem isStarProjection_unit (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H)) :
    IsStarProjection (F 1) := by
  constructor
  · change F 1 * F 1 = F 1
    rw [← map_mul, one_mul]
  · change star (F 1) = F 1
    rw [← map_star, star_one]

theorem oppositeMatrixAction_unit_offDiagonal
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (hF : ∀ i j, i ≠ j → block (F 1) i j = 0) :
    ∀ i j, i ≠ j → block (oppositeMatrixAction J hJ F 1) i j = 0 := by
  intro i j hij
  rw [← MulOpposite.op_one, block_oppositeMatrixAction, hF j i hij.symm, star_zero]
  apply ContinuousLinearMap.ext
  intro x
  simp only [antiunitaryConj_apply, zero_apply, map_zero]

theorem oppositeMatrixAction_unit_anchor
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (i : I) (hF : block (F 1) i i = 1) :
    block (oppositeMatrixAction J hJ F 1) i i = 1 := by
  rw [← MulOpposite.op_one, block_oppositeMatrixAction, hF, star_one]
  apply ContinuousLinearMap.ext
  intro x
  exact hJ x

variable {P : Type*} [Ring P] [StarRing P] [Algebra ℂ P]

/-- The modular anchor on the actual joint supported Hilbert space.
The corner commutation relation is supplied by the modular theorem
for the chosen corner representation. -/
theorem exists_modular_grid_pair
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (π : P →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (π a) (antiunitaryConj J (star (π b))))
    (F : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (hblock : ∀ a i j, block (F a) i j ∈ Set.range π)
    (hF : ∀ i j, i ≠ j → block (F 1) i j = 0)
    (i₀ : I) (Ω : H) (hF1 : block (F 1) i₀ i₀ = 1) :
    ∃ Q : Grid I I H →L[ℂ] Grid I I H,
    ∃ L : A →⋆ₐ[ℂ] (SupportSubspace Q →L[ℂ] SupportSubspace Q),
    ∃ R : Aᵐᵒᵖ →⋆ₐ[ℂ] (SupportSubspace Q →L[ℂ] SupportSubspace Q),
    ∃ ξ : SupportSubspace Q,
      IsStarProjection Q ∧
      (∀ a b, Commute (L a) (R b)) ∧ ‖ξ‖ = ‖Ω‖ ∧
      ∀ a, IsStarProjection a →
        ‖L a (R (MulOpposite.op a) ξ)‖ ^ 2 =
          (⟪block (F a) i₀ i₀ Ω, antiunitaryConj J (star (block (F a) i₀ i₀)) Ω⟫_ℂ).re := by
  let G := oppositeMatrixAction J hJ F
  have hG := oppositeMatrixAction_unit_offDiagonal J hJ F hF
  let d := fun i => block (F 1) i i
  let e := fun i => block (G 1) i i
  have hd : ∀ i, IsStarProjection (d i) := isStarProjection_diagonal_block _ (isStarProjection_unit F) hF
  have he : ∀ i, IsStarProjection (e i) := isStarProjection_diagonal_block _ (isStarProjection_unit G) hG
  have hf1 : F 1 = diagonalProjection d hd := diagonal_eq_of_offDiagonal _ (isStarProjection_unit F) hF
  have hg1 : G 1 = diagonalProjection e he := diagonal_eq_of_offDiagonal _ (isStarProjection_unit G) hG
  have hi : d i₀ Ω = Ω := by change block (F 1) i₀ i₀ Ω = Ω; rw [hF1]; rfl
  have hj : e i₀ Ω = Ω := by
    change block (G 1) i₀ i₀ Ω = Ω
    rw [oppositeMatrixAction_unit_anchor J hJ F i₀ hF1]
    rfl
  have hc := commute_blocks_oppositeMatrixAction J hJ π hcomm F hblock
  let f := gridLeft (J := I) F
  let g := gridRight (I := I) G
  have hfg := commute_gridLeft_gridRight F G hc
  let ξ := supportedAnchor F G d e hd he hf1 hg1 i₀ i₀ Ω hi hj
  refine ⟨jointSupport f g, jointLeft f g hfg, jointRight f g hfg, ξ,
    isStarProjection_jointSupport f g hfg, commute_jointLeft_jointRight f g hfg, ?_, ?_⟩
  · exact norm_anchor i₀ i₀ Ω
  · intro a ha
    have hb : IsStarProjection (MulOpposite.op a) := by
      constructor
      · exact congrArg MulOpposite.op ha.isIdempotentElem.eq
      · exact congrArg MulOpposite.op ha.isSelfAdjoint.star_eq
    have h := norm_sq_joint_grid_anchor F G hc d e hd he hf1 hg1 i₀ i₀ Ω hi hj a
      (MulOpposite.op a) ha hb
    change ‖jointLeft f g hfg a (jointRight f g hfg (MulOpposite.op a) ξ)‖ ^ 2 =
      (⟪block (F a) i₀ i₀ Ω, block (G (MulOpposite.op a)) i₀ i₀ Ω⟫_ℂ).re at h
    rw [block_oppositeMatrixAction] at h
    exact h

end Candidate2SpatialModularPair

#print axioms Candidate2SpatialModularPair.isStarProjection_diagonal_block
#print axioms Candidate2SpatialModularPair.diagonal_eq_of_offDiagonal
#print axioms Candidate2SpatialModularPair.oppositeMatrixAction_unit_offDiagonal
#print axioms Candidate2SpatialModularPair.oppositeMatrixAction_unit_anchor
#print axioms Candidate2SpatialModularPair.exists_modular_grid_pair
