import ReplicaPhaseFloor
import TwoSidedFloorTransfer
import ProperlyInfiniteNormalExtraction

/-! Turn the scalar phase-replica limit on a concrete inclusion into the
matrix lower floor for the Hermitian part of the extracted map. -/

open Filter ContinuousLinearMap CStarMatrix
open scoped Topology BigOperators InnerProductSpace Matrix ComplexOrder
namespace ExpectationGap.ReplicaOperatorFloor
open TwoSidedFloor ReplicaPhaseFloor ReplicaMatrixCompression CubeRootOrientation
  Candidate2Hermitian LocalizedColumnBound RectangularObservation

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

variable {P A H d I : Type*} [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype d] [DecidableEq d]
private abbrev Mat (n V : Type*) := CStarMatrix n n V
private abbrev Big (k : ℕ) (d V : Type*) := Mat (Fin k × d) V
private abbrev Vect (n H : Type*) [NormedAddCommGroup H] := PiLp 2 fun _ : n => H

def representedHom (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    Mat d P →⋆ₙₐ[ℂ] ((Vect d H) →L[ℂ] (Vect d H)) where
  toFun Y := matrixOp ρ (ofMatrix.symm Y)
  map_zero' := by
    apply ContinuousLinearMap.ext; intro v; apply (WithLp.ext_iff 2).mpr; funext i
    simp [matrixOp, rectangle_apply]
  map_add' X Y := represented_add ρ (ofMatrix.symm X) (ofMatrix.symm Y)
  map_mul' X Y := represented_mul ρ (ofMatrix.symm X) (ofMatrix.symm Y)
  map_star' X := matrixOp_conjTranspose ρ (ofMatrix.symm X)
  map_smul' c X := by
    apply ContinuousLinearMap.ext; intro v; apply (WithLp.ext_iff 2).mpr; funext i
    simp [matrixOp, rectangle_apply, Finset.smul_sum]

theorem representedHom_one (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    representedHom (d := d) ρ 1 = 1 := by
  apply ContinuousLinearMap.ext; intro v; apply (WithLp.ext_iff 2).mpr; funext i
  change (matrixOp ρ (1 : Matrix d d P) v) i = v i
  rw [matrixOp, rectangle_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem representedHom_injective (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ) :
    Function.Injective (representedHom (d := d) ρ) :=
  (matrixOp_injective ρ hρ).comp ofMatrix.symm.injective

def vectorEntry (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    (v : Vect d H) (p : d × d) : P →L[ℂ] ℂ :=
  ((innerSL ℂ (v p.1)).comp (ContinuousLinearMap.apply ℂ H (v p.2))).comp
    (ExpectationGap.Statement.boundedInclusion ρ hρ)

theorem observe_vector (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    (v : Vect d H) (Y : Mat d P) :
    observe (vectorEntry ρ hρ v) Y = realCoefficient (representedHom ρ Y) v := by
  change (∑ p : d × d, (⟪v p.1, ρ (Y p.1 p.2) (v p.2)⟫_ℂ).re) =
    (⟪v, matrixOp ρ (ofMatrix.symm Y) v⟫_ℂ).re
  simp only [PiLp.inner_apply, matrixOp, rectangle_apply, inner_sum, Complex.re_sum,
    Fintype.sum_prod_type]
  rfl

theorem observe_vector_mono (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    (v : Vect d H) : Monotone (observe (vectorEntry ρ hρ v)) := by
  intro Y Z h
  rw [observe_vector, observe_vector]
  exact realCoefficient_mono (OrderHomClass.mono (representedHom ρ) h) v

private theorem real_vec_swap (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : P) (a b : H) :
    (⟪a, ρ x b⟫_ℂ).re = (⟪b, ρ (star x) a⟫_ℂ).re := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) _ _

private theorem symmetrized_sum (t : d × d → ℝ) :
    (∑ p : d × d, (t p + t p.swap) / 2) = ∑ p, t p := by
  have h : (∑ p : d × d, t p.swap) = ∑ p, t p :=
    Fintype.sum_equiv (Equiv.prodComm d d) _ _ (fun _ => rfl)
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

/-- The original scalar floor holds at every matrix level of the Hermitian
part of the common WOT limit. All order assumptions on the entry array
are finite, and only for actual effects of the range. -/
theorem matrixFloor_hermitianPart_of_phase_corners
    (j : P →⋆ₐ[ℂ] A) (ρ : P →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    (L : Filter I) [L.NeBot] (hfree : ∀ a, ∀ᶠ b in L, a ≠ b)
    (q : I → I → A →L[ℂ] P) (R : I → A →L[ℂ] P) (S : A →L[ℂ] P) (δ C : ℝ)
    (hstar : ∀ i j x, star (q i j x) = q j i (star x))
    (hin : ∀ i x, Tendsto (fun a => ContinuousLinearMapWOT.ofCLM (ρ (q i a x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (R i x)))))
    (hout : ∀ x, Tendsto (fun a => ContinuousLinearMapWOT.ofCLM (ρ (R a x))) L
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ρ (S x)))))
    (hcorner : ∀ (n : Type) [Fintype n] [DecidableEq n] (Z : Mat n P), 0 ≤ Z → Z ≤ 1 →
      ∀ (k : ℕ), 0 < k → ∀ f : Fin k × n → I, Function.Injective f →
      ∃ T : Big k n A →L[ℂ] Big k n P, ‖T‖ ≤ C ∧
        (∀ u v, u ≠ v → ∀ x : A, T (ofMatrix (Matrix.single u v x)) u v = q (f u) (f v) x) ∧
        clone k Z - (δ:ℂ) • 1 ≤ phaseTwirl T (clone k (ofMatrix ((ofMatrix.symm Z).map j)))) :
    MatrixFloor j ρ (hermitianPart S) δ := by
  intro n _ X hX0 hX1
  classical
  let Z : Mat n P := ofMatrix X
  let Y := X.map j
  let W : Mat n A := ofMatrix Y
  have hZ0 : 0 ≤ Z := by
    apply (NonUnitalStarAlgHom.map_le_map_iff (representedHom (d := n) ρ) (representedHom_injective ρ hρ)).mp
    simpa only [map_zero] using (show 0 ≤ representedHom ρ Z from hX0)
  have hZ1 : Z ≤ 1 := by
    apply (NonUnitalStarAlgHom.map_le_map_iff (representedHom (d := n) ρ) (representedHom_injective ρ hρ)).mp
    rw [representedHom_one]
    exact hX1
  have hX : X.conjTranspose = X :=
    matrixOp_injective ρ hρ ((matrixOp_conjTranspose ρ X).trans (IsSelfAdjoint.of_nonneg hX0).adjoint_eq)
  have hY : Y.conjTranspose = Y := by
    ext a b
    simpa only [Y, Matrix.map_apply, Matrix.conjTranspose_apply, map_star] using
      congrArg (fun U : Matrix n n P => j (U a b)) hX
  let F := matrixOp ρ X - (δ : ℂ) • 1
  have hs : IsSelfAdjoint ((δ : ℂ) • (1 : (Vect n H) →L[ℂ] (Vect n H))) := by
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hF : IsSelfAdjoint F := (IsSelfAdjoint.of_nonneg hX0).sub hs
  apply le_of_realCoefficient_le hF (amplify_selfAdjoint ρ _ (hermitianPart_map_star S) Y hY)
  intro v
  rw [realCoefficient_hermitianPart_of_selfAdjoint ρ S Y hY]
  let ℓ := vectorEntry ρ hρ v
  let m (p : n × n) (a : I) := (ℓ p (R a (W p.1 p.2))).re
  let t (p : n × n) := (ℓ p (S (W p.1 p.2))).re
  have hp := phase_floor_at_iterated_limit L hfree W Z δ C q ℓ (observe_vector_mono ρ hρ v)
    m t Prod.swap (fun p a b => ?_) (fun p a => ?_) (fun p => ?_) (hcorner n Z hZ0 hZ1)
  · rw [observe_vector, map_sub, map_smul, representedHom_one, symmetrized_sum] at hp
    exact hp.trans_eq (observe_vector ρ hρ v (ofMatrix (Y.map S)))
  · change (⟪v p.1, ρ (q b a (W p.1 p.2)) (v p.2)⟫_ℂ).re =
      (⟪v p.2, ρ (q a b (W p.2 p.1)) (v p.1)⟫_ℂ).re
    rw [real_vec_swap ρ, hstar]
    have hh : star (W p.1 p.2) = W p.2 p.1 :=
      congrFun (congrFun hY p.2) p.1
    rw [hh]
  · exact (Complex.continuous_re.tendsto _).comp
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (hin a (W p.1 p.2))) (v p.2) (v p.1))
  · exact (Complex.continuous_re.tendsto _).comp
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (hout (W p.1 p.2))) (v p.2) (v p.1))

end
end ExpectationGap.ReplicaOperatorFloor
