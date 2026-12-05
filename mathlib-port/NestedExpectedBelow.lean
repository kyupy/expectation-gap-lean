import DoubleFoldSubcut

/-! The double folding square specializes to the concrete outer projection
corner on each side, taking any expected inner cut back below that projection. -/
noncomputable section
namespace ExpectationGap.NestedExpectedBelow
open Candidate2AlgebraCorner Candidate2FiniteBranch ConcreteVectorState CarrierAmplification
open MixedLocalSubcuts MixedExpectedCutGeometry
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 450000 in
theorem flatten (N : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (i : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (p : P.toStarSubalgebra) (hp : IsStarProjection p)
    (h : SomeExpected (corner N (i p) (hp.map i)) (corner P p hp) (inducedCorner N P i p hp)) :
    ExpectedBelow N P i p :=
  DoubleFoldSubcut.fold N P (corner N (i p) (hp.map i)) (corner P p hp)
    i (inducedCorner N P i p hp) (embedding N (i p) (hp.map i)) (embedding P p hp)
    (DoubleFoldSubcut.from_cut N (i p) (hp.map i)) (DoubleFoldSubcut.from_cut P p hp)
    (inducedCorner_embed N P i p hp) p (embedding_unit P p hp) h
end ExpectationGap.NestedExpectedBelow
