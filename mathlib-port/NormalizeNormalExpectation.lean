import NormalizeBimoduleExpectation
import UltraweakOperations

/-!
# Normality of the normalized expectation

Left multiplication by a fixed element of a concrete von Neumann
algebra is ultraweakly continuous. This transfers the genuine ultraweak
continuity of a bimodule map to the same normalization used in
`NormalizeBimoduleExpectation`.
-/

noncomputable section
open scoped Topology

namespace Candidate2Normalize

open ExpectationGap.ConcreteVectorState ExpectationGap.UltraweakOperations

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra
private theorem sqrt_mem (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M)
    (hx0 : 0 ≤ x) : CFC.sqrt x ∈ M := by
  let a : M.toStarSubalgebra := ⟨x, hx⟩
  have hsa : IsSelfAdjoint x := IsSelfAdjoint.of_nonneg hx0
  have hsa' : IsSelfAdjoint a := Subtype.ext hsa.star_eq
  have hmap : ((cfc Real.sqrt a : M.toStarSubalgebra) : H →L[ℂ] H) = cfc Real.sqrt x :=
    M.toStarSubalgebra.subtype.map_cfc Real.sqrt a Real.continuous_sqrt.continuousOn
      continuous_subtype_val hsa' hsa
  rw [CFC.sqrt_eq_real_sqrt x hx0, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero), ← hmap]
  exact (cfc Real.sqrt a).property

/-- The order inherited from the ambient Loewner order is the star order. -/
theorem concreteStarOrderedRing (M : VonNeumannAlgebra H) : StarOrderedRing M.toStarSubalgebra := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro a b hab c
    exact add_le_add_right (show a.val ≤ b.val from hab) c.val
  · intro x
    constructor
    · intro hx
      let r := CFC.sqrt x.val
      refine ⟨⟨r, sqrt_mem M x.property hx⟩, Subtype.ext ?_⟩
      change x.val = star r * r
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x.val)).star_eq,
        CFC.sqrt_mul_sqrt_self x.val hx]
    · rintro ⟨z, rfl⟩
      exact star_mul_self_nonneg z.val

attribute [local instance] concreteStarOrderedRing

/-- Fixed inverse multiplication preserves concrete ultraweak continuity. -/
theorem continuous_ultraweak_normalizeWithUnit (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (S : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (u : P.toStarSubalgebraˣ)
    (hS : Continuous[ultraweakTopology M, ultraweakTopology P] (fun X : WOTCarrier M ↦
      normToWOT P (S (wotToNorm M X)))) :
    Continuous[ultraweakTopology M, ultraweakTopology P] (fun X : WOTCarrier M ↦
      normToWOT P (normalizeWithUnit u S (wotToNorm M X))) := by
  exact @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) (ultraweakTopology P)
    _ _ (continuous_ultraweak_mul_left P (↑u⁻¹ : P.toStarSubalgebra)) hS

/-- The same normalized map is a conditional expectation and is
ultraweakly continuous, given a positive normal bimodule map with a
strictly positive scalar unit floor. -/
theorem exists_ultraweak_expectation_of_positive_floor (M : VonNeumannAlgebra H)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
    (S : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hS : ∀ x, 0 ≤ x → 0 ≤ S x)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ p x, S (x * j p) = S x * p)
    (hNormal : Continuous[ultraweakTopology M, ultraweakTopology P] (fun X : WOTCarrier M ↦
      normToWOT P (S (wotToNorm M X))))
    {c : ℝ} (hc : 0 < c) (hfloor : algebraMap ℝ P.toStarSubalgebra c ≤ S 1) :
    ∃ E : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      ExpectationGap.Statement.IsExpectation j E ∧
        Continuous[ultraweakTopology M, ultraweakTopology P] (fun X : WOTCarrier M ↦
          normToWOT P (E (wotToNorm M X))) := by
  have hu := isUnit_of_positive_floor hc hfloor
  exact ⟨normalizeWithUnit hu.unit S,
    normalizeWithUnit_isExpectation j S hS hL hR hu.unit hu.unit_spec,
    continuous_ultraweak_normalizeWithUnit M P S hu.unit hNormal⟩

end Candidate2Normalize
