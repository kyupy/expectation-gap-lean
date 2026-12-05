import ProperlyInfiniteFloorExtraction

/-! The original finite square corner, before and after a simultaneous
cube-root twirl. The order here is the actual C*-matrix order. Neither
orthogonal-range exhaustion nor complete boundedness of the initial
map is assumed. -/

open CStarMatrix ContinuousLinearMap
open scoped Classical Matrix Topology BigOperators

namespace ExpectationGap.ProperlyInfiniteMatrixCorner
open IsometryMatrixTransport SignedConcreteTransport ProperlyInfiniteNormalExtraction
open ReplicaOperatorFloor ProperlyInfiniteFloorExtraction LocalizedColumnBound ReplicaMatrixCompression CubeRootOrientation

noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

section ConcreteCorners
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H) {n : Type*} [Fintype n] [DecidableEq n]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H
local notation "MatA" => CStarMatrix n n A
local notation "MatP" => CStarMatrix n n P

private def cornerLinear (hMN : P ≤ A) (T : A →L[ℂ] P) (u : n → P) :
    MatA →ₗ[ℂ] MatP where
  toFun X := ofMatrix <| cutEntries P u u
    (T (embedEntries A ((StarSubalgebra.inclusion hMN) ∘ u) ((StarSubalgebra.inclusion hMN) ∘ u)
      (ofMatrix.symm X)))
  map_add' X Y := by
    ext i j
    simp [embedEntries, cutEntries, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [embedEntries, cutEntries, Finset.smul_sum]

set_option backward.isDefEq.respectTransparency false in
/-- Synthesize a matrix into the original algebra, apply the original
map once, and compress its value. -/
def squareCorner (hMN : P ≤ A) (T : A →L[ℂ] P) (u : n → P) : MatA →L[ℂ] MatP :=
  { cornerLinear M N hMN T u with
    cont := by
      change Continuous (fun X : n → n → A => fun i j =>
        star (u i) * T (embedEntries A ((StarSubalgebra.inclusion hMN) ∘ u)
          ((StarSubalgebra.inclusion hMN) ∘ u) (Matrix.of X)) * u j)
      have he : Continuous (fun X : n → n → A =>
          embedEntries A ((StarSubalgebra.inclusion hMN) ∘ u) ((StarSubalgebra.inclusion hMN) ∘ u)
            (Matrix.of X)) := by
        unfold embedEntries
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        exact (continuous_const.mul (continuous_apply_apply i j)).mul continuous_const
      exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_const.mul (T.continuous.comp he)).mul continuous_const }

private theorem family_gram (v : ℕ → P)
    (hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (f : n → ℕ) (hf : Function.Injective f) (i j : n) :
    star (M.toStarSubalgebra.subtype (v (f i))) * M.toStarSubalgebra.subtype (v (f j)) =
      @ite Op (i = j) (Classical.propDecidable _) 1 0 := by
  have h := congrArg M.toStarSubalgebra.subtype (hv (f i) (f j))
  by_cases he : i = j
  · subst j
    simpa only [map_star, map_mul, map_one, ite_true] using h
  · have hne : f i ≠ f j := fun hij => he (hf hij)
    simpa only [hne, he, ↓reduceIte, map_star, map_mul, map_zero] using h

/-- The whole concrete corner, not only its matching entries, has the
original norm cap. -/
theorem squareCorner_norm_le (hMN : P ≤ A) (T : A →L[ℂ] P) (v : ℕ → P)
    (hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (f : n → ℕ) (hf : Function.Injective f) :
    ‖squareCorner M N hMN T (v ∘ f)‖ ≤ ‖T‖ := by
  let Q := squareCorner M N hMN T (v ∘ f)
  apply Q.opNorm_le_bound (norm_nonneg T)
  intro X
  have h := cornerMap_rectangular_cap A P T (StarSubalgebra.inclusion hMN ∘ (v ∘ f))
    (StarSubalgebra.inclusion hMN ∘ (v ∘ f)) (v ∘ f) (v ∘ f) (ofMatrix.symm X)
    (fun _ => rfl) (fun _ => rfl) (fun i j => by
      change star (M.toStarSubalgebra.subtype (v (f i))) * M.toStarSubalgebra.subtype (v (f j)) = _
      exact family_gram M v hv f hf i j) (fun i j => by
      change star (M.toStarSubalgebra.subtype (v (f i))) * M.toStarSubalgebra.subtype (v (f j)) = _
      exact family_gram M v hv f hf i j)
  change ‖represented M.toStarSubalgebra.subtype (ofMatrix.symm (Q X))‖ ≤ ‖T‖ * ‖represented N.toStarSubalgebra.subtype (ofMatrix.symm X)‖ at h
  rw [norm_represented_eq_cstarMatrix M.toStarSubalgebra.subtype Subtype.val_injective (Q X),
    norm_represented_eq_cstarMatrix N.toStarSubalgebra.subtype Subtype.val_injective X] at h
  exact h

private theorem embed_single (u : n → A) (i j : n) (x : A) :
    embedEntries A u u (Matrix.single i j x) = u i * x * star (u j) := by
  unfold embedEntries
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · simp

/-- Exact coefficient of a singleton matrix, at every position (also
on the diagonal). -/
theorem squareCorner_single (hMN : P ≤ A) (T : A →L[ℂ] P) (v : ℕ → P)
    (f : n → ℕ) (i j : n) (x : A) :
    squareCorner M N hMN T (v ∘ f) (ofMatrix (Matrix.single i j x)) i j =
      entryMap M N hMN T v (f i) (f j) x := by
  change (cutEntries P (v ∘ f) (v ∘ f)
    (T (embedEntries A (StarSubalgebra.inclusion hMN ∘ (v ∘ f)) (StarSubalgebra.inclusion hMN ∘ (v ∘ f))
      (Matrix.single i j x)))) i j = _
  rw [embed_single]
  rfl

private theorem map_embedEntries (hMN : P ≤ A) (u : n → P) (X : MatP) :
    embedEntries A (StarSubalgebra.inclusion hMN ∘ u) (StarSubalgebra.inclusion hMN ∘ u)
      (ofMatrix.symm (X.map (StarSubalgebra.inclusion hMN))) =
    StarSubalgebra.inclusion hMN (embedEntries P u u (ofMatrix.symm X)) := by
  simp only [embedEntries, map_sum, map_mul, map_star]
  rfl

/-- Transport the scalar floor of the original map to the true order of
every finite square C*-matrix corner. -/
theorem squareCorner_floor (hMN : P ≤ A) (T : A →L[ℂ] P) (δ : ℝ)
    (hT : ∀ a : P, 0 ≤ (a : Op) → (a : Op) ≤ 1 →
      (a : Op) - (δ : ℂ) • 1 ≤ (T (StarSubalgebra.inclusion hMN a) : Op))
    (v : ℕ → P) (hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (f : n → ℕ) (hf : Function.Injective f)
    (Y : MatP) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    Y - (δ : ℂ) • 1 ≤ squareCorner M N hMN T (v ∘ f) (Y.map (StarSubalgebra.inclusion hMN)) := by
  let R := representedHom (d := n) M.toStarSubalgebra.subtype
  have hR1 : R 1 = 1 := representedHom_one _
  have hy0 : 0 ≤ R Y := by simpa only [map_zero] using OrderHomClass.mono R hY0
  have hy1 : R Y ≤ 1 := (OrderHomClass.mono R hY1).trans_eq hR1
  apply (NonUnitalStarAlgHom.map_le_map_iff R (representedHom_injective _ Subtype.val_injective)).mp
  rw [map_sub, map_smul, hR1]
  change R Y - (δ : ℂ) • 1 ≤ IsometryMatrixTransport.block P (cutEntries P (v ∘ f) (v ∘ f)
    (T (embedEntries A (StarSubalgebra.inclusion hMN ∘ (v ∘ f))
      (StarSubalgebra.inclusion hMN ∘ (v ∘ f))
      (ofMatrix.symm (Y.map (StarSubalgebra.inclusion hMN))))))
  rw [map_embedEntries]
  apply cornerMap_square_floor A P hMN T δ hT (v ∘ f) (ofMatrix.symm Y) _ hy0 hy1
  intro i j
  change star (M.toStarSubalgebra.subtype (v (f i))) * M.toStarSubalgebra.subtype (v (f j)) = _
  exact family_gram M v hv f hf i j

end ConcreteCorners

section MatrixInclusion

variable {U V n : Type*} [CStarAlgebra U] [CStarAlgebra V] [PartialOrder U] [PartialOrder V]
  [StarOrderedRing U] [StarOrderedRing V] [Fintype n] [DecidableEq n]

/-- Apply a unital star homomorphism entrywise, as a unital homomorphism
of the square matrix algebras. -/
def matrixHom (j : U →⋆ₐ[ℂ] V) : CStarMatrix n n U →⋆ₐ[ℂ] CStarMatrix n n V where
  toFun X := X.map j
  map_one' := by
    ext a b
    by_cases he : a = b <;> simp [CStarMatrix.one_apply, he]
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp
  map_mul' X Y := by ext; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' X := by ext; simp [CStarMatrix.star_apply, map_star]
  commutes' c := by
    ext a b
    by_cases he : a = b <;> simp [CStarMatrix.algebraMap_apply, he, AlgHomClass.commutes]

private theorem matrixHom_phase (j : U →⋆ₐ[ℂ] V) (s : n → ZMod 3) :
    matrixHom j ((phaseMask (A := U) s : unitary (CStarMatrix n n U)) : CStarMatrix n n U) =
      ((phaseMask (A := V) s : unitary (CStarMatrix n n V)) : CStarMatrix n n V) := by
  apply CStarMatrix.ext
  intro a b
  change j ((Matrix.diagonal _) a b) = (Matrix.diagonal _) a b
  by_cases he : a = b
  · subst b; simp only [Matrix.diagonal_apply_eq, map_smul, map_one]
  · simp only [Matrix.diagonal_apply_ne _ he, map_zero]

private theorem matrixHom_clone {d : Type*} [Fintype d] [DecidableEq d] (j : U →⋆ₐ[ℂ] V)
    (k : ℕ) (Y : CStarMatrix d d U) :
    matrixHom j (clone k Y) = clone k (Y.map j) := by
  apply CStarMatrix.ext
  intro a b
  change j ((k:ℂ)⁻¹ • Y a.2 b.2) = (k:ℂ)⁻¹ • j (Y a.2 b.2)
  exact map_smul _ _ _

end MatrixInclusion

section FiniteTwirl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H

/-- All input data for the finite-corner hypothesis of the simultaneous
twirl/replica limit lemma, built from the original bounded map itself. -/
theorem finite_phase_corner (hMN : P ≤ A) (T : A →L[ℂ] P) (δ : ℝ)
    (hT : ∀ y : P, 0 ≤ (y : Op) → (y : Op) ≤ 1 →
      (y : Op) - (δ : ℂ) • 1 ≤ (T (StarSubalgebra.inclusion hMN y) : Op))
    (v : ℕ → P) (hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    {d : Type*} [Fintype d] [DecidableEq d]
    (Y : CStarMatrix d d P) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    ∀ (k : ℕ), 0 < k → ∀ f : Fin k × d → ℕ, Function.Injective f →
      ∃ Q : CStarMatrix (Fin k × d) (Fin k × d) A →L[ℂ] CStarMatrix (Fin k × d) (Fin k × d) P,
        ‖Q‖ ≤ ‖T‖ ∧ (∀ a b, a ≠ b → ∀ x : A, Q (ofMatrix (Matrix.single a b x)) a b =
          entryMap M N hMN T v (f a) (f b) x) ∧
        clone k Y - (δ : ℂ) • 1 ≤ phaseTwirl Q (clone k (Y.map (StarSubalgebra.inclusion hMN))) := by
  intro k hk f hf
  let Q := squareCorner M N hMN T (v ∘ f)
  let j := StarSubalgebra.inclusion hMN
  have hF := (phaseTwirl_effect_and_norm (matrixHom (n := Fin k × d) j) Q
    (matrixHom_phase j) δ (squareCorner_floor M N hMN T δ hT v hv f hf)).1
    (clone k Y) (clone_nonneg hk hY0) (clone_le_one hk hY1)
  rw [matrixHom_clone] at hF
  exact ⟨Q, squareCorner_norm_le M N hMN T v hv f hf,
    fun a b _ x => squareCorner_single M N hMN T v f a b x, hF⟩

/-- A scalar effect floor on the original tester supplies *all* finite
phase corners in the normal extraction theorem, with the original norm
and the unchanged floor parameter. -/
theorem hasPhaseCorners_of_effect_floor (hMN : P ≤ A) (T : A →L[ℂ] P) (δ : ℝ)
    (hT : ∀ y : P, 0 ≤ (y : Op) → (y : Op) ≤ 1 →
      (y : Op) - (δ : ℂ) • 1 ≤ (T (StarSubalgebra.inclusion hMN y) : Op)) :
    HasPhaseCorners M N hMN T δ := by
  intro v hv d _ _ Y hY0 hY1
  exact finite_phase_corner M N hMN T δ hT v hv Y hY0 hY1

end FiniteTwirl
end
end ExpectationGap.ProperlyInfiniteMatrixCorner
