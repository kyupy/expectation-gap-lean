import CentralCarrierCoverRow
import CentralCarrierCornerLift
import SigmaFiniteProjectionCorner
import TwoSidedUniversalAverage

/-! Restriction of a normal Hermitian bimodule retraction to an arbitrary
projection corner, and selection of a nonzero corner with a faithful
normal state below any prescribed nonzero projection. -/
noncomputable section
open scoped Topology
namespace ExpectationGap.FaithfulRetractionCorner
open Candidate2AlgebraCorner Candidate2FiniteBranch Candidate2CornerFixed CarrierAmplification
  ConcreteVectorState TwoSidedUniversalAverage SigmaFiniteProjectionCorner
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 95000
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
variable (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
local notation "A" => M.toStarSubalgebra
local notation "B" => P.toStarSubalgebra

/-- Normal retraction; neither positivity nor a bound of one is required. -/
structure Retraction (R : A →L[ℂ] B) : Prop where
  normal : NormalMap M P R
  hermitian : ∀ x, R (star x) = star (R x)
  fixes : ∀ a, R (j a) = a
  left : LeftModuleMap j R
  right : RightModuleMap j R

variable {H' K' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- Transport a retraction through a supported, normal, split corner
diagram. No comparison of nested corner Hilbert subtypes occurs in the proof. -/
theorem of_corner_diagram
    (U : VonNeumannAlgebra H') (V : VonNeumannAlgebra K')
    (i : V.toStarSubalgebra →⋆ₐ[ℂ] U.toStarSubalgebra)
    (R : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hR : Retraction M P j R)
    (u : U.toStarSubalgebra →⋆ₙₐ[ℂ] M.toStarSubalgebra)
    (v : V.toStarSubalgebra →⋆ₙₐ[ℂ] P.toStarSubalgebra)
    (hu : NormalMap U M u) (hv : Function.Injective v)
    (L : U.toStarSubalgebra →L[ℂ] M.toStarSubalgebra) (hL : ∀ x, L x = u x)
    (D : P.toStarSubalgebra →L[ℂ] V.toStarSubalgebra) (hD : NormalMap P V D)
    (q : P.toStarSubalgebra) (hs : ∀ x, j q * u x * j q = u x)
    (hc : ∀ a, v (D a) = q * a * q) (hi : ∀ a, u (i a) = j (v a)) :
    ∃ T, Retraction U V i T := by
  let T := D.comp (R.comp L)
  have ht (x) : v (T x) = R (u x) := by
    change v (D (R (L x))) = _
    rw [hL, hc, ← hR.left q (u x), ← hR.right (j q * u x) q, hs]
  have hn : NormalMap U M L := by
    have hh : ⇑L = ⇑u := funext hL
    rw [hh]; exact hu
  refine ⟨T, ⟨hD.comp (hR.normal.comp hn), ?_, ?_, ?_, ?_⟩⟩
  · intro x
    apply hv
    exact (ht (star x)).trans ((congrArg R (map_star u x)).trans ((hR.hermitian _).trans
      ((congrArg star (ht x).symm).trans (map_star v _).symm)))
  · intro a
    apply hv
    rw [ht, hi, hR.fixes]
  · intro a x
    apply hv
    rw [ht, map_mul, hi, hR.left, map_mul, ht]
  · intro x a
    apply hv
    rw [ht, map_mul, hi, hR.right, map_mul, ht]

/-- Each projection corner restricts the same given retraction. -/
theorem exists_restricted (R : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hR : Retraction M P j R) (q : P.toStarSubalgebra) (hq : IsStarProjection q) :
    ∃ T, Retraction (corner M (j q) (hq.map j)) (corner P q hq) (inducedCorner M P j q hq) T :=
  of_corner_diagram M P j (corner M (j q) (hq.map j)) (corner P q hq)
    (inducedCorner M P j q hq) R hR
    (embedding M (j q) (hq.map j)) (embedding P q hq)
    (continuous_corner_embedding M (j q) (hq.map j)) (embedding_injective P q hq)
    (CarrierLift.extendL M (j q) (hq.map j)) (fun _ => rfl)
    (CarrierLift.compressL P q hq) (normal_compression P q hq) q
    (fun x => (mem_range_embedding_iff M (j q) (hq.map j) _).mp ⟨x, rfl⟩)
    (embedding_compression P q hq) (inducedCorner_embed M P j q hq)

end ExpectationGap.FaithfulRetractionCorner
#print axioms ExpectationGap.FaithfulRetractionCorner.of_corner_diagram
#print axioms ExpectationGap.FaithfulRetractionCorner.exists_restricted
