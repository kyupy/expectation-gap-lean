import NormalExpectationTransport

/-! Turn a star homomorphism with an explicitly identified inverse into an
equivalence. Its inverse is definitionally that same map, hence normality
does not pass through an opaque classical choice. -/
noncomputable section
namespace ExpectationGap.NormalFoldEquivalence
open Candidate2FiniteBranch ConcreteVectorState
attribute [local instance] cstarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
def ofInverse (f : A →⋆ₐ[ℂ] B) (g : B → A)
    (hg : Function.LeftInverse g f) (hf : Function.RightInverse g f) : A ≃⋆ₐ[ℂ] B where
  toFun := f
  invFun := g
  left_inv := hg
  right_inv := hf
  map_mul' := map_mul f
  map_add' := map_add f
  map_smul' := map_smul f
  map_star' := map_star f

variable {H J K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem normal_comp_equiv_symm (X : VonNeumannAlgebra H) (Y : VonNeumannAlgebra J) (Z : VonNeumannAlgebra K)
    (a : X.toStarSubalgebra ≃⋆ₐ[ℂ] Y.toStarSubalgebra) (b : Y.toStarSubalgebra ≃⋆ₐ[ℂ] Z.toStarSubalgebra)
    (ha : NormalMap Y X a.symm) (hb : NormalMap Z Y b.symm) : NormalMap Z X (a.trans b).symm := ha.comp hb
end ExpectationGap.NormalFoldEquivalence
