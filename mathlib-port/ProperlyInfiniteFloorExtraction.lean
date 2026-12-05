import ReplicaOperatorFloor

/-! Combine the two normal entry limits and the matrix floor on every finite
phase corner to obtain the same normal Hermitian completely bounded tester. -/
open Filter ContinuousLinearMap CStarMatrix
open scoped Topology BigOperators Matrix ComplexOrder

namespace ExpectationGap.ProperlyInfiniteFloorExtraction
open ProperlyInfiniteNormalExtraction ReplicaOperatorFloor TwoSidedFloor ReplicaMatrixCompression
  CubeRootOrientation Candidate2Hermitian DistinctEntryNormality PointwiseWOT ColumnOrbit
  UltraweakOperations
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
private abbrev Mat (n V : Type*) := CStarMatrix n n V
private abbrev Big (k : ℕ) (d V : Type*) := Mat (Fin k × d) V

/-- Finite input required of the original tester and its chosen isometries. -/
def HasPhaseCorners (hMN : P ≤ A) (T : A →L[ℂ] P) (δ : ℝ) : Prop :=
  ∀ (w : ℕ → P), (∀ i j, star (w i) * w j = if i = j then 1 else 0) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (Z : Mat n P), 0 ≤ Z → Z ≤ 1 →
    ∀ (k : ℕ), 0 < k → ∀ f : Fin k × n → ℕ, Function.Injective f →
      ∃ Q : Big k n A →L[ℂ] Big k n P, ‖Q‖ ≤ ‖T‖ ∧
        (∀ u v, u ≠ v → ∀ x : A, Q (ofMatrix (Matrix.single u v x)) u v =
          entryMap M N hMN T w (f u) (f v) x) ∧
        clone k Z - (δ:ℂ) • 1 ≤ phaseTwirl Q (clone k
          (ofMatrix ((ofMatrix.symm Z).map (StarSubalgebra.inclusion hMN))))

/-- Both conclusions apply to a single extracted map and a single free
filter. No complete bound or matrix floor for the initial scalar tester
is assumed. Here the finite input is separated to expose the precise bridge. -/
theorem exists_normal_hermitian_cb_floor_of_phase_corners (hMN : P ≤ A)
    (T : A →L[ℂ] P) (δ : ℝ) (hT : IsUltraweaklyContinuous M N T)
    (hstar : ∀ x, T (star x) = star (T x))
    (u v : P) (hu : star u * u = 1) (hv : star v * v = 1) (hvu : star v * u = 0)
    (hc : HasPhaseCorners M N hMN T δ) :
    ∃ E : A →L[ℂ] P, IsUltraweaklyContinuous M N E ∧ (∀ x, E (star x) = star (E x)) ∧
      RectangularBound (N := N) ‖T‖ (ofBoundedLinearMap M E) ∧
      MatrixFloor (StarSubalgebra.inclusion hMN) M.toStarSubalgebra.subtype E δ := by
  obtain ⟨w, l, R, S, hw, hfree, hcap, _hRN, hSN, hin, hout⟩ :=
    exists_normal_cb_entry_extraction M N hMN T hT u v hu hv hvu
  refine ⟨hermitianPart S, continuous_ultraweak_hermitianPart N M S hSN, hermitianPart_map_star S, ?_, ?_⟩
  · intro m n X
    exact (rectangularCap_of_concrete hcap).hermitian (Fin m) (Fin n) X
  · apply matrixFloor_hermitianPart_of_phase_corners (StarSubalgebra.inclusion hMN)
      M.toStarSubalgebra.subtype Subtype.val_injective (l : Filter ℕ)
      (fun a => (eventually_gt_atTop a).filter_mono hfree |>.mono (fun _ h => Nat.ne_of_lt h))
      (entryMap M N hMN T w) R S δ ‖T‖ (entryMap_star_swap M N hMN T hstar w)
    · exact fun i x => tendsto_pi_nhds.mp (hin i) x
    · exact tendsto_pi_nhds.mp hout
    · exact hc w hw

end
end ExpectationGap.ProperlyInfiniteFloorExtraction
