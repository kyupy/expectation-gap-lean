import FiniteBranchCornerExpectation
import NormalCornerFolding
import TransportCutExpectation

/-! # A nested trace corner as the single concrete corner of its lifted cut
The concrete Hilbert subtypes differ. Extension by zero and compression
identify the corresponding algebras normally, rather than definitionally. -/
noncomputable section
open ContinuousLinearMap
open scoped ComplexOrder
namespace Candidate2SingleProjective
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


open Candidate2FlattenCore

set_option maxHeartbeats 1100000 in
theorem fold_expectation
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (C : VonNeumannAlgebra U)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (e : C.toStarSubalgebra →⋆ₙₐ[ℂ] P.toStarSubalgebra)
    (he : Function.Injective e) (hen : NormalMap C P e)
    (k : P.toStarSubalgebra → C.toStarSubalgebra)
    (hk : ∀ a, e (k a) = e 1 * a * e 1)
    (c : C.toStarSubalgebra) (hc : IsStarProjection c)
    (i : (corner C c hc).toStarSubalgebra →⋆ₐ[ℂ]
      (corner N (j (e c)) ((hc.map e).map j)).toStarSubalgebra)
    (hcompat : ∀ b, embedding N (j (e c)) ((hc.map e).map j) (i b) =
      j (e (embedding C c hc b)))
    (h : ∃ E : (corner N (j (e c)) ((hc.map e).map j)).toStarSubalgebra →L[ℂ]
        (corner C c hc).toStarSubalgebra, IsExpectation i E ∧
        NormalMap (corner N (j (e c)) ((hc.map e).map j)) (corner C c hc) E) :
    ∃ E : (corner N (j (e c)) ((hc.map e).map j)).toStarSubalgebra →L[ℂ]
        (corner P (e c) (hc.map e)).toStarSubalgebra,
      IsExpectation (cornerInclusion N P j (e c) (hc.map e)) E ∧
        NormalMap (corner N (j (e c)) ((hc.map e).map j)) (corner P (e c) (hc.map e)) E := by
  let f := fold C P e c hc
  let l := cornerInclusion N P j (e c) (hc.map e)
  have hf : Function.Bijective f := ⟨inj_fold C P e c hc he,
      (fold_unfold C P e c hc k hk).surjective⟩
  have hfl (b) : l (f b) = i b := by
    apply embedding_injective N (j (e c)) ((hc.map e).map j)
    exact (embedding_cornerInclusion N P j (e c) (hc.map e) (f b)).trans
      ((congrArg j (embed_fold C P e c hc b)).trans (hcompat b).symm)
  obtain ⟨E,hE,hEn⟩ := h
  exact ⟨(boundedInclusion f hf.1).comp E,
    Candidate2FlattenTransport.transport_expectation i l f hf hfl E hE, (fold_normal C P e c hc hen).comp hEn⟩

end Candidate2SingleProjective
#print axioms Candidate2SingleProjective.fold_expectation
