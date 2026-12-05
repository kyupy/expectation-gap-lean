import CentralCarrierExpectation
import CentralCarrierCoverRow

/-! An actual normally expected corner yields a normally expected nonzero
central summand, using the maximal partial-isometry cover of the central
carrier. No family of coefficients, finite maps, or strong-limit identity
is required as data. -/

noncomputable section
open Filter Topology
open scoped BigOperators
namespace ExpectationGap.CarrierAmplification

open Candidate2AlgebraCorner Candidate2FiniteBranch Candidate2CornerFixed
open CentralCarrierRow CentralSupport CarrierExpectation
open ConcreteVectorState Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem expected_from_cover (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : NormalMap P M j)
    (p : P.toStarSubalgebra) (hp : IsStarProjection p)
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (hE : IsExpectation (inducedCorner M P j p hp) E)
    (hn : NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E)
    (z : P.toStarSubalgebra) (hz : IsStarProjection z)
    (hrow : ∃ C : Set (K →L[ℂ] K), ∃ r : Row p C,
      (∀ k, z * r.v k = r.v k) ∧ ∀ x, Tendsto (fun F : Finset C => (q r F).val x) atTop (𝓝 (z.val x))) :
    ∃ F : (corner M (j z) (hz.map j)).toStarSubalgebra →L[ℂ] (corner P z hz).toStarSubalgebra,
      IsExpectation (inducedCorner M P j z hz) F ∧ NormalMap (corner M (j z) (hz.map j)) (corner P z hz) F := by
  let C := hrow.choose
  let r : Row p C := hrow.choose_spec.choose
  have hs := hrow.choose_spec.choose_spec
  exact exists_on_resolving_cut (ι := C) M P j p hp (inducedCorner M P j p hp)
    (inducedCorner_embed M P j p hp) E hE hn r z hz hs.1 hs.2 (inducedCorner M P j z hz)
    (inducedCorner_embed M P j z hz) (inducedCorner_normal M P j hj z hz)

set_option maxHeartbeats 1400000 in
/-- The canonical inclusion on the actual central carrier has a genuine
normal CP bimodule retraction, not just a central positive functional. -/
theorem exists_central_carrier_expectation (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : NormalMap P M j)
    (p : P.toStarSubalgebra) (hp : IsStarProjection p)
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (hE : IsExpectation (inducedCorner M P j p hp) E)
    (hn : NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E) :
    let z := carrierElement P p
    let hz := carrierElement_projection P p
    ∃ F : (corner M (j z) (hz.map j)).toStarSubalgebra →L[ℂ] (corner P z hz).toStarSubalgebra,
      IsExpectation (inducedCorner M P j z hz) F ∧ NormalMap (corner M (j z) (hz.map j)) (corner P z hz) F :=
  expected_from_cover M P j hj p hp E hE hn (carrierElement P p) (carrierElement_projection P p)
    (exists_resolving_row P p hp)

end ExpectationGap.CarrierAmplification
#print axioms ExpectationGap.CarrierAmplification.exists_central_carrier_expectation
