import DistinctEntryNormality
import SignedConcreteTransport

/-! Apply the signed-entry extraction directly to a concrete inclusion with
two orthogonal-range isometries. No countable matrix-unit exhaustion or
corner transport back is needed. The conclusion is actual normality and a
genuine finite rectangular norm cap; preservation of the matrix floor is
not asserted. -/

open Set Filter ContinuousLinearMap
open scoped Classical Topology BigOperators Matrix

set_option maxHeartbeats 900000

namespace ExpectationGap.ProperlyInfiniteNormalExtraction

open CommonExtractionLimits DistinctEntryNormality SignedConcreteTransport
  IsometryMatrixTransport UltraweakOperations ConcreteVectorState PointwiseWOT ColumnOrbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H

private noncomputable def sandwich {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] (a b : D) : D →L[ℂ] D :=
  ((ContinuousLinearMap.mul ℂ D).flip b).comp (ContinuousLinearMap.mul ℂ D a)

private theorem sandwich_apply {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] (a b x : D) :
    sandwich a b x = a * x * b := rfl

/-- The original map's matching (i,j) coefficient using synthesis and
analysis through the selected range isometries. -/
noncomputable def entryMap (hMN : P ≤ A) (T : A →L[ℂ] P) (v : ℕ → P) (i j : ℕ) :
    A →L[ℂ] P :=
  (sandwich (star (v i)) (v j)).comp
    (T.comp (sandwich (StarSubalgebra.inclusion hMN (v i))
      (star (StarSubalgebra.inclusion hMN (v j)))))

@[simp] theorem entryMap_apply (hMN : P ≤ A) (T : A →L[ℂ] P) (v : ℕ → P) (i j : ℕ) (x : A) :
    entryMap M N hMN T v i j x =
      star (v i) * T (StarSubalgebra.inclusion hMN (v i) * x *
        star (StarSubalgebra.inclusion hMN (v j))) * v j := rfl


/-- Hermitian input maps exchange the two oriented positions under star. -/
theorem entryMap_star_swap (hMN : P ≤ A) (T : A →L[ℂ] P)
    (hT : ∀ x, T (star x) = star (T x)) (v : ℕ → P) (i j : ℕ) (x : A) :
    star (entryMap M N hMN T v i j x) = entryMap M N hMN T v j i (star x) := by
  simp only [entryMap_apply, star_mul, star_star, ← hT, mul_assoc]

private theorem normal_entryMap (hMN : P ≤ A) (T : A →L[ℂ] P) (v : ℕ → P)
    (hT : IsUltraweaklyContinuous M N T) (i j : ℕ) :
    IsUltraweaklyContinuous M N (entryMap M N hMN T v i j) := by
  let a := StarSubalgebra.inclusion hMN (v i)
  let b := star (StarSubalgebra.inclusion hMN (v j))
  have hpre : Continuous[ultraweakTopology N, ultraweakTopology N]
      (fun X : WOTCarrier N => normToWOT N (a * wotToNorm N X * b)) :=
    @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology N) (ultraweakTopology N) _ _
      (continuous_ultraweak_mul_right N b) (continuous_ultraweak_mul_left N a)
  have hmid : Continuous[ultraweakTopology N, ultraweakTopology M]
      (fun X : WOTCarrier N => normToWOT M (T (a * wotToNorm N X * b))) :=
    @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology N) (ultraweakTopology M) _ _ hT hpre
  have hpost : Continuous[ultraweakTopology M, ultraweakTopology M]
      (fun X : WOTCarrier M => normToWOT M (star (v i) * wotToNorm M X * v j)) :=
    @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology M) (ultraweakTopology M) _ _
      (continuous_ultraweak_mul_right M (v j)) (continuous_ultraweak_mul_left M (star (v i)))
  have hc : Continuous[ultraweakTopology N, ultraweakTopology M]
      ((fun X : WOTCarrier M => normToWOT M (star (v i) * wotToNorm M X * v j)) ∘
        (fun X : WOTCarrier N => normToWOT M (T (a * wotToNorm N X * b)))) :=
    @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology M) (ultraweakTopology M) _ _ hpost hmid
  unfold IsUltraweaklyContinuous
  have hinverse (Y : P) : wotToNorm M (normToWOT M Y) = Y := rfl
  simpa only [entryMap_apply, Function.comp_def, hinverse, a, b] using hc

private theorem entryMap_rectangular_cap (hMN : P ≤ A) (T : A →L[ℂ] P) (v : ℕ → P)
    (hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0) :
    HasEntryRectangularCap M N (entryMap M N hMN T v) ‖T‖ := by
  intro m n r c hr hc X
  let i : P →⋆ₐ[ℂ] A := StarSubalgebra.inclusion hMN
  let vR : Fin m → P := fun j => v (r j)
  let vC : Fin n → P := fun j => v (c j)
  refine norm_entry_maps_corner_le M N T (i ∘ vR) (i ∘ vC) vR vC X
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro j k
    change star (M.toStarSubalgebra.subtype (v (r j))) *
      M.toStarSubalgebra.subtype (v (r k)) = _
    have h := congrArg M.toStarSubalgebra.subtype (hv (r j) (r k))
    by_cases hj : j = k
    · subst k
      simpa only [map_star, map_mul, map_one, ite_true] using h
    · have hne : r j ≠ r k := fun he => hj (hr he)
      simpa only [hne, hj, ↓reduceIte, map_star, map_mul, map_zero] using h
  · intro j k
    change star (M.toStarSubalgebra.subtype (v (c j))) *
      M.toStarSubalgebra.subtype (v (c k)) = _
    have h := congrArg M.toStarSubalgebra.subtype (hv (c j) (c k))
    by_cases hj : j = k
    · subst k
      simpa only [map_star, map_mul, map_one, ite_true] using h
    · have hne : c j ≠ c k := fun he => hj (hc he)
      simpa only [hne, hj, ↓reduceIte, map_star, map_mul, map_zero] using h

/-- The first properly infinite extraction step, from the original
bounded normal map to an actual normal cb map. The same chosen matrix
filter applies to all finite tests; no matrix effect floor is claimed here. -/
theorem exists_normal_cb_entry_extraction (hMN : P ≤ A) (T : A →L[ℂ] P)
    (hT : IsUltraweaklyContinuous M N T)
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0) :
    ∃ (w : ℕ → P) (l : Ultrafilter ℕ) (R : ℕ → A →L[ℂ] P) (S : A →L[ℂ] P),
      (∀ i j, star (w i) * w j = if i = j then 1 else 0) ∧
      (l : Filter ℕ) ≤ atTop ∧
      RectangularBound (N := N) ‖T‖ (ofBoundedLinearMap M S) ∧
      (∀ i, IsUltraweaklyContinuous M N (R i)) ∧ IsUltraweaklyContinuous M N S ∧
      (∀ i, Tendsto (fun j => ofBoundedLinearMap M (entryMap M N hMN T w i j)) (l : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M (R i)))) ∧
      Tendsto (fun i => ofBoundedLinearMap M (R i)) (l : Filter ℕ)
        (𝓝 (ofBoundedLinearMap M S)) := by
  obtain ⟨w, hw⟩ := exists_countable_isometries u v hu hv hvu
  obtain ⟨l, R, S, hl, hS, hRn, hSn, hRlim, hSlim⟩ :=
    exists_normal_rectangularly_bounded_iterated_entry_limits M N
      (entryMap M N hMN T w) (norm_nonneg T) (entryMap_rectangular_cap M N hMN T w hw)
      (normal_entryMap M N hMN T w hT)
  exact ⟨w, l, R, S, hw, hl, hS, hRn, hSn, hRlim, hSlim⟩

end ExpectationGap.ProperlyInfiniteNormalExtraction
