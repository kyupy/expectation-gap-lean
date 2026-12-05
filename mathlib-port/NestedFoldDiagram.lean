import NormalFoldEquivalence
import NormalCornerFolding

/-! Full normal folding square, including relabeling by the actual target
projection before the dependent diagram is constructed. -/
noncomputable section
namespace ExpectationGap.NestedFoldDiagram
open Candidate2CornerFixed Candidate2FlattenCore Candidate2AlgebraCorner Candidate2FiniteBranch ConcreteVectorState
open NormalFoldEquivalence
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (C : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
  (e : C.toStarSubalgebra →⋆ₙₐ[ℂ] P.toStarSubalgebra)
  (c : C.toStarSubalgebra) (hc : IsStarProjection c)
  (d : P.toStarSubalgebra) (hd : IsStarProjection d)

structure Diagram where
  iso : (corner C c hc).toStarSubalgebra ≃⋆ₐ[ℂ] (corner P d hd).toStarSubalgebra
  forward : NormalMap (corner C c hc) (corner P d hd) iso
  backward : NormalMap (corner P d hd) (corner C c hc) iso.symm
  commutes : ∀ x, embedding P d hd (iso x) = e (embedding C c hc x)

private theorem left_of_right {A B : Type*} (f : A → B) (g : B → A) (hi : Function.Injective f)
    (h : Function.RightInverse g f) : Function.LeftInverse g f :=
  fun x => hi (h (f x))

set_option maxHeartbeats 350000 in
def canonical (hi : Function.Injective e) (hn : NormalMap C P e)
    (k : P.toStarSubalgebra → C.toStarSubalgebra) (hk : NormalMap P C k)
    (h : ∀ a, e (k a) = e 1 * a * e 1) :
    Diagram C P e c hc (e c) (hc.map e) := by
  let f := fold C P e c hc
  let g := unfoldCut C P e c hc k
  have hr := fold_unfold C P e c hc k h
  exact ⟨ofInverse f g (left_of_right f g (inj_fold C P e c hc hi) hr) hr,
    fold_normal C P e c hc hn, unfold_normal C P e c hc k hk, embed_fold C P e c hc⟩

def relabelled (hEq : e c = d) (hi : Function.Injective e) (hn : NormalMap C P e)
    (k : P.toStarSubalgebra → C.toStarSubalgebra) (hk : NormalMap P C k)
    (h : ∀ a, e (k a) = e 1 * a * e 1) : Diagram C P e c hc d hd := by
  subst d
  exact canonical C P e c hc hi hn k hk h

section Nested
variable (M : VonNeumannAlgebra K) (p : M.toStarSubalgebra) (hp : IsStarProjection p)
local notation "Q" => corner M p hp
local notation "v" => embedding M p hp
def nested (r : (Q).toStarSubalgebra) (hr : IsStarProjection r)
    (s : M.toStarSubalgebra) (hs : IsStarProjection s) (he : v r = s) :
    Diagram Q M v r hr s hs :=
  relabelled Q M v r hr s hs he (embedding_injective M p hp) (continuous_corner_embedding M p hp)
    (compression M p hp) (normal_compression M p hp) (fun a =>
      (embedding_compression M p hp a).trans (congrArg (fun z : M.toStarSubalgebra => z*a*z)
        (embedding_unit M p hp).symm))
end Nested
end ExpectationGap.NestedFoldDiagram
