import InfiniteProjectionCorner
import ConcreteCornerAlgebra

/-! Finiteness of a represented projection is finiteness of its concrete
range corner's unit. The maps are compression and extension by zero. -/
noncomputable section
namespace ExpectationGap.InfiniteProjectionCorner
open Candidate2AlgebraCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_corner_one (P : VonNeumannAlgebra H) (q : P.toStarSubalgebra)
    (hq : IsStarProjection q) (hf : IsFinite P q.val) : IsFinite (corner P q hq) 1 := by
  intro v hv hvinit _
  let a : (corner P q hq).toStarSubalgebra := ⟨v,hv⟩
  let e := embedding P q hq
  have he : e 1 = q := embedding_unit P q hq
  have ha : star a * a = 1 := Subtype.ext hvinit
  have hinit : star (e a) * e a = q := by
    calc
      _ = e (star a * a) := by rw [map_mul, map_star]
      _ = q := (congrArg e ha).trans he
  have hleft : q * e a = e a := by
    calc
      _ = e 1 * e a := congrArg (· * e a) he.symm
      _ = e a := (map_mul e 1 a).symm.trans (congrArg e (one_mul a))
  have h := hf (e a).val (e a).property (congrArg Subtype.val hinit) (congrArg Subtype.val hleft)
  have hf' : a * star a = 1 := by
    apply embedding_injective P q hq
    change e (a * star a) = e 1
    rw [map_mul, map_star, he]
    exact Subtype.ext h
  exact congrArg Subtype.val hf'

end ExpectationGap.InfiniteProjectionCorner
#print axioms ExpectationGap.InfiniteProjectionCorner.finite_corner_one
