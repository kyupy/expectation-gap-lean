import NormalCoefficientSupport
import FinitePullbackPinch

/-! Support of a normal positive coefficient, without a tracial or
centrality hypothesis. -/

noncomputable section
open ContinuousLinearMap Set Filter
open scoped Topology InnerProduct InnerProductSpace ComplexOrder CStarAlgebra

namespace ExpectationGap.NormalCoefficientSupport
open Candidate2CornerFixed
open ExpectationGap.ConcreteVectorState ExpectationGap.DecreasingEffects
attribute [local instance] cstarAlgebra
attribute [local instance] Candidate2Normalize.concreteStarOrderedRing

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 650000 in
/-- The support witness for a positive normal functional on the actual corner. -/
theorem exists_positive_support (M : VonNeumannAlgebra H)
    (θ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hn : Continuous[ultraweakTopology M, inferInstance]
      (fun a : WOTCarrier M => θ (wotToNorm M a)))
    (hm : 0 < (θ 1).re) :
    ∃ (s : M.toStarSubalgebra) (hs : IsStarProjection s), s ≠ 0 ∧ θ (1 - s) = 0 ∧
      (∀ a : M.toStarSubalgebra, θ (star a * a) = 0 ↔ a * s = 0) ∧
      (∀ a : (Candidate2AlgebraCorner.corner M s hs).toStarSubalgebra,
        Candidate2FinitePullback.restrictCorner M s hs θ (star a * a) = 0 → a = 0) := by
  let ξ := Candidate2DominatedGNS.cyclicVector θ
  have hval (a : M.toStarSubalgebra) : functional θ.gnsStarAlgHom ξ a = θ a := by
    rw [functional_apply]
    change ⟪ξ, θ.gnsStarAlgHom a (Candidate2DominatedGNS.cyclicVector θ)⟫_ℂ = θ a
    rw [Candidate2DominatedGNS.gns_apply_cyclicVector]
    change ⟪(θ.toPreGNS 1 : θ.GNS), (θ.toPreGNS a : θ.GNS)⟫_ℂ = θ a
    rw [UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp
  have hx : ξ ≠ 0 := by
    intro h
    have hθ : θ 1 = 0 := by
      rw [← hval 1, functional_apply, h, inner_zero_left]
    rw [hθ, Complex.zero_re] at hm
    exact (lt_irrefl 0) hm
  have hnorm : NormalCoefficient M θ.gnsStarAlgHom ξ := by
    unfold NormalCoefficient
    simpa only [hval] using hn
  obtain ⟨s, hs, hs0, hsξ, hnull⟩ := exists_coefficient_support M θ.gnsStarAlgHom ξ hnorm hx
  have hθs : θ (1 - s) = 0 := by
    rw [← hval, functional_apply, map_sub, map_one, sub_apply, one_apply_eq_self,
      hsξ, sub_self, inner_zero_right]
  have hθnull (a : M.toStarSubalgebra) : θ (star a * a) = 0 ↔ a * s = 0 := by
    rw [← hval, functional_eq_zero_iff_norm_sq M θ.gnsStarAlgHom ξ, hnull]
  refine ⟨s, hs, hs0, hθs, hθnull, fun a ha => ?_⟩
  let b := Candidate2AlgebraCorner.embedding M s hs a
  have hb : θ (star b * b) = 0 := by
    simpa only [Candidate2FinitePullback.restrictCorner_apply, map_mul, map_star] using ha
  have hbs := (hθnull b).mp hb
  have hsup : s * b * s = b :=
    (Candidate2AlgebraCorner.mem_range_embedding_iff M s hs b).mp ⟨a, rfl⟩
  have hb0 : b = 0 := by rw [← hsup, mul_assoc, hbs, mul_zero]
  exact Candidate2AlgebraCorner.embedding_injective M s hs
    (hb0.trans (map_zero (Candidate2AlgebraCorner.embedding M s hs)).symm)

end ExpectationGap.NormalCoefficientSupport

