import FiniteBranchAssembly

/-! # Normal folding of an embedded projection corner
For a nonunital concrete star embedding e with corner retraction k,
the cut at c of the source is normally isomorphic to the cut at e(c)
of the target. The inverse is compression after extension by zero.
The formulas do not identify the two representation spaces. -/
noncomputable section
open Candidate2FiniteBranch Candidate2AlgebraCorner Candidate2CornerFixed ExpectationGap.ConcreteVectorState
open scoped ComplexOrder
namespace Candidate2FlattenCore
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (C : VonNeumannAlgebra U) (P : VonNeumannAlgebra K)
  (e : C.toStarSubalgebra →⋆ₙₐ[ℂ] P.toStarSubalgebra)
  (c : C.toStarSubalgebra) (hc : IsStarProjection c)
def fold : (corner C c hc).toStarSubalgebra →⋆ₐ[ℂ] (corner P (e c) (hc.map e)).toStarSubalgebra :=
  supportedHomIntoCorner P (e c) (hc.map e) (e.comp (embedding C c hc))
    (congrArg e (embedding_unit C c hc))
theorem embed_fold (x : (corner C c hc).toStarSubalgebra) :
    embedding P (e c) (hc.map e) (fold C P e c hc x) = e (embedding C c hc x) := by
  unfold fold
  apply embedding_supportedHom
theorem inj_fold (hi : Function.Injective e) : Function.Injective (fold C P e c hc) := by
  unfold fold
  apply supportedHom_injective
  exact hi.comp (embedding_injective C c hc)
theorem fold_normal (h : NormalMap C P e) :
    NormalMap (corner C c hc) (corner P (e c) (hc.map e)) (fold C P e c hc) := by
  have h' : NormalMap (corner C c hc) C (embedding C c hc) := continuous_corner_embedding C c hc
  exact (normal_compression P (e c) (hc.map e)).comp (h.comp h')
variable (k : P.toStarSubalgebra → C.toStarSubalgebra)
def unfoldCut (x : (corner P (e c) (hc.map e)).toStarSubalgebra) :
    (corner C c hc).toStarSubalgebra := compression C c hc (k (embedding P (e c) (hc.map e) x))
theorem unfold_normal (h : NormalMap P C k) :
    NormalMap (corner P (e c) (hc.map e)) (corner C c hc) (unfoldCut C P e c hc k) := by
  have h' : NormalMap (corner P (e c) (hc.map e)) P (embedding P (e c) (hc.map e)) :=
    continuous_corner_embedding P _ _
  exact (normal_compression C c hc).comp (h.comp h')
theorem fold_unfold (hk : ∀ a, e (k a) = e 1 * a * e 1) :
    Function.RightInverse (unfoldCut C P e c hc k) (fold C P e c hc) := by
  intro x
  let a := embedding P (e c) (hc.map e) x
  apply embedding_injective P (e c) (hc.map e)
  change embedding P (e c) (hc.map e) (fold C P e c hc (compression C c hc (k a))) = a
  rw [embed_fold, embedding_compression, map_mul, map_mul, hk]
  have hl : e 1 * e c = e c := (map_mul e 1 c).symm.trans (congrArg e (one_mul c))
  have hr : e c * e 1 = e c := (map_mul e c 1).symm.trans (congrArg e (mul_one c))
  calc
    e c * (e 1 * a * e 1) * e c = (e c * e 1) * a * (e 1 * e c) := by simp only [mul_assoc]
    _ = a := by rw [hl,hr]; exact (mem_range_embedding_iff P (e c) (hc.map e) a).mp ⟨x,rfl⟩
end Candidate2FlattenCore
#print axioms Candidate2FlattenCore.fold_unfold
#print axioms Candidate2FlattenCore.fold_normal
#print axioms Candidate2FlattenCore.unfold_normal
#print axioms Candidate2FlattenCore.inj_fold
