import FiniteBranchCornerExpectation
import NormalCornerFolding

/-! # A nested trace corner as the single concrete corner of its lifted cut
The concrete Hilbert subtypes differ. Extension by zero and compression
identify the corresponding algebras normally, rather than definitionally. -/
noncomputable section
open ContinuousLinearMap
open scoped ComplexOrder
namespace Candidate2FlattenedCorner
open Candidate2AlgebraCorner Candidate2CornerFixed Candidate2FiniteBranch ExpectationGap.Statement
open ExpectationGap.ConcreteVectorState
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def cornerInclusion (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (t : P.toStarSubalgebra) (ht : IsStarProjection t) :
    (corner P t ht).toStarSubalgebra →⋆ₐ[ℂ] (corner N (j t) (ht.map j)).toStarSubalgebra :=
  supportedHomIntoCorner N (j t) (ht.map j) (j.toNonUnitalStarAlgHom.comp (embedding P t ht))
    (by change j (embedding P t ht 1) = j t; rw [embedding_unit])

theorem embedding_cornerInclusion (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (t : P.toStarSubalgebra) (ht : IsStarProjection t) (a) :
    embedding N (j t) (ht.map j) (cornerInclusion N P j t ht a) = j (embedding P t ht a) :=
  embedding_supportedHom N (j t) (ht.map j) (j.toNonUnitalStarAlgHom.comp (embedding P t ht))
    (by change j (embedding P t ht 1) = j t; rw [embedding_unit]) a

section Flatten
variable (P : VonNeumannAlgebra K) (p : P.toStarSubalgebra) (hp : IsStarProjection p)
variable (c : (corner P p hp).toStarSubalgebra) (hc : IsStarProjection c)

abbrev flatten := Candidate2FlattenCore.fold (corner P p hp) P (embedding P p hp) c hc
abbrev unflatten := Candidate2FlattenCore.unfoldCut (corner P p hp) P (embedding P p hp) c hc (compression P p hp)

theorem embedding_flatten (x : (corner (corner P p hp) c hc).toStarSubalgebra) :
    embedding P (embedding P p hp c) (hc.map (embedding P p hp)) (flatten P p hp c hc x) =
      embedding P p hp (embedding (corner P p hp) c hc x) :=
  Candidate2FlattenCore.embed_fold (corner P p hp) P (embedding P p hp) c hc x

theorem flatten_injective : Function.Injective (flatten P p hp c hc) :=
  Candidate2FlattenCore.inj_fold (corner P p hp) P (embedding P p hp) c hc (embedding_injective P p hp)

theorem unflatten_rightInverse : Function.RightInverse (unflatten P p hp c hc) (flatten P p hp c hc) := by
  apply Candidate2FlattenCore.fold_unfold
  intro a
  exact (embedding_compression P p hp a).trans
    (congrArg (fun q : P.toStarSubalgebra => q * a * q) (embedding_unit P p hp).symm)

theorem flatten_surjective : Function.Surjective (flatten P p hp c hc) :=
  (unflatten_rightInverse P p hp c hc).surjective

theorem unflatten_leftInverse : Function.LeftInverse (unflatten P p hp c hc) (flatten P p hp c hc) :=
  fun x => (flatten_injective P p hp c hc) (unflatten_rightInverse P p hp c hc (flatten P p hp c hc x))

theorem flatten_normal :
    NormalMap (corner (corner P p hp) c hc) (corner P (embedding P p hp c) (hc.map (embedding P p hp)))
      (flatten P p hp c hc) :=
  Candidate2FlattenCore.fold_normal (corner P p hp) P (embedding P p hp) c hc (continuous_corner_embedding P p hp)

theorem unflatten_normal :
    NormalMap (corner P (embedding P p hp c) (hc.map (embedding P p hp))) (corner (corner P p hp) c hc)
      (unflatten P p hp c hc) :=
  Candidate2FlattenCore.unfold_normal (corner P p hp) P (embedding P p hp) c hc
    (compression P p hp) (normal_compression P p hp)
end Flatten


end Candidate2FlattenedCorner
#print axioms Candidate2FlattenedCorner.flatten_surjective
#print axioms Candidate2FlattenedCorner.unflatten_rightInverse
#print axioms Candidate2FlattenedCorner.unflatten_normal
