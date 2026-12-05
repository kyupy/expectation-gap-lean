import NestedFoldDiagram
import MixedLocalSubcuts

/-! Double folding before specialization of either outer Hilbert space. -/
noncomputable section
namespace ExpectationGap.DoubleFoldSubcut
open Candidate2AlgebraCorner Candidate2FiniteBranch CarrierAmplification ConcreteVectorState Statement
open MixedLocalSubcuts MixedExpectedCutGeometry NormalExpectationTransport
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 600000
variable {H K L J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

structure EmbeddingData (X : VonNeumannAlgebra L) (N : VonNeumannAlgebra H)
    (e : X.toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra) where
  inj : Function.Injective e
  norm : NormalMap X N e
  inv : N.toStarSubalgebra → X.toStarSubalgebra
  invNorm : NormalMap N X inv
  support : ∀ a, e (inv a) = e 1 * a * e 1

def from_cut (N : VonNeumannAlgebra H) (p : N.toStarSubalgebra) (hp : IsStarProjection p) :
    EmbeddingData (corner N p hp) N (embedding N p hp) :=
  ⟨embedding_injective N p hp, Candidate2CornerFixed.continuous_corner_embedding N p hp,
    compression N p hp, normal_compression N p hp, fun a => (embedding_compression N p hp a).trans
      (congrArg (fun q : N.toStarSubalgebra => q*a*q) (embedding_unit N p hp).symm)⟩

private theorem below_unit {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (p : B) (hf : f 1 = p) (c : A) : p * f c = f c :=
  (congrArg (· * f c) hf.symm).trans ((map_mul f 1 c).symm.trans (congrArg f (one_mul c)))

theorem fold (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K) (X : VonNeumannAlgebra L)
    (R : VonNeumannAlgebra J) (i : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (j : R.toStarSubalgebra →⋆ₐ[ℂ] X.toStarSubalgebra)
    (e : X.toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra) (f : R.toStarSubalgebra →⋆ₙₐ[ℂ] P.toStarSubalgebra)
    (hE : EmbeddingData X N e) (hF : EmbeddingData R P f)
    (hf : ∀ x, e (j x) = i (f x)) (p : P.toStarSubalgebra) (hp : f 1 = p)
    (h : SomeExpected X R j) : ExpectedBelow N P i p := by
  let c := h.choose
  let hc := h.choose_spec.choose
  have hC := h.choose_spec.choose_spec
  let g := f c
  let hg := hc.map f
  let t := j c
  let ht := hc.map j
  let U := corner X t ht
  let V := corner R c hc
  let M := corner N (i g) (hg.map i)
  let Q := corner P g hg
  let inner := inducedCorner X R j c hc
  let outer := inducedCorner N P i g hg
  let S := NestedFoldDiagram.relabelled X N e t ht (i g) (hg.map i) (hf c) hE.inj hE.norm hE.inv hE.invNorm hE.support
  let D := NestedFoldDiagram.canonical R P f c hc hF.inj hF.norm hF.inv hF.invNorm hF.support
  have hcomm (x : V.toStarSubalgebra) : S.iso (inner x) = outer (D.iso x) := by
    apply embedding_injective N (i g) (hg.map i)
    exact (S.commutes (inner x)).trans ((congrArg e (inducedCorner_embed X R j c hc x)).trans
      ((hf (embedding R c hc x)).trans ((congrArg i (D.commutes x).symm).trans
        (inducedCorner_embed N P i g hg (D.iso x)).symm)))
  have hg0 : g ≠ 0 := fun hz => hC.1 (hF.inj (hz.trans (map_zero f).symm))
  exact ⟨g, hg, hg0, below_unit f p hp c,
    exists_transport_normal_expectation U M V Q inner outer S.iso D.iso S.backward D.forward
      hcomm hC.2.choose hC.2.choose_spec.1 hC.2.choose_spec.2⟩
end ExpectationGap.DoubleFoldSubcut
