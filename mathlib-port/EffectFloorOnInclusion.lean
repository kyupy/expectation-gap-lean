import ExpectationGapStatement
import ConcreteEffectBound
import HermitianSymmetrization

namespace ExpectationGap.Statement
open Candidate2Hermitian Candidate2Effects
variable {A P : Type*} [CStarAlgebra A] [CStarAlgebra P]
variable [PartialOrder P] [StarOrderedRing P]

/-- The Hermitian part of any unital tester gives the effect floor on the inclusion. -/
theorem inclusion_effect_floor (j : P →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P) (hT : boundedUnital T) (a : P) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a - algebraMap ℝ P (opDefect j hj T / 2) ≤ hermitianPart T (j a) := by
  let I := boundedInclusion j hj
  let S := (hermitianPart T).comp I
  have hSi : S 1 = 1 := by
    change hermitianPart T (j 1) = 1
    rw [map_one j]
    exact hermitianPart_unital T hT
  have hS (x : P) (hx : IsSelfAdjoint x) : IsSelfAdjoint (S x) := by
    change IsSelfAdjoint (hermitianPart T (j x))
    apply hermitianPart_selfAdjoint
    change star (j x) = j x
    rw [← map_star, hx.star_eq]
  have hI (x : P) : I (star x) = star (I x) := map_star j x
  exact effect_floor_of_defect S hSi hS a ha ha1 _ (restriction_opDefect_le T I hI)

end ExpectationGap.Statement
