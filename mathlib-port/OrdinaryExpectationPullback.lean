import OrdinaryLiftedDefect
import BimoduleCompletePositivity

/-!
# Pull a concrete corner expectation back to the original inclusion

The cutting projection need only commute with the represented smaller
algebra; it need not be central in the ambient von Neumann algebra.
-/

noncomputable section
open ContinuousLinearMap
open scoped Topology CStarAlgebra InnerProductSpace
namespace ExpectationGap.OrdinaryExpectationPullback
open Candidate2AlgebraCorner
open ExpectationGap.Statement ExpectationGap.OrdinaryLiftedDefect
open ExpectationGap.ConcreteVectorState
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H K J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

set_option maxHeartbeats 1000000 in
theorem exists_expectation_of_concrete_corner
    (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] A)
    (q : M.toStarSubalgebra) (hq : IsStarProjection q)
    (hcomm : ∀ p, Commute q (π (j p)))
    (B : VonNeumannAlgebra J)
    (k : B.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
    (jC : B.toStarSubalgebra →⋆ₐ[ℂ] (corner M q hq).toStarSubalgebra)
    (hag : ∀ p, jC (k.symm p) = compression M q hq (π (j p)))
    (E : (corner M q hq).toStarSubalgebra →L[ℂ] B.toStarSubalgebra)
    (hE : IsExpectation jC E) :
    ∃ F : A →L[ℂ] P.toStarSubalgebra, IsExpectation j F := by
  let kc : B.toStarSubalgebra →L[ℂ] P.toStarSubalgebra :=
    k.toAlgEquiv.toLinearEquiv.toLinearMap.mkContinuous 1
      (fun x => by rw [one_mul]; exact le_of_eq (StarAlgEquiv.norm_map k x))
  let F := kc.comp (E.comp ((boundedCompression M q hq).comp (boundedInclusion π hπ)))
  have hF (a : A) : F a = k (E (compression M q hq (π a))) := rfl
  have hEpos (a : (corner M q hq).toStarSubalgebra) (ha : 0 ≤ a) : 0 ≤ E a := by
    obtain ⟨Ecp, hcp⟩ := hE.1
    have heqa : Ecp a = E a := DFunLike.congr_fun hcp a
    exact heqa ▸ map_nonneg Ecp ha
  have hcompression (a : M.toStarSubalgebra) (ha : 0 ≤ a) :
      0 ≤ compression M q hq a := by
    let D := definingProjection M q hq
    change 0 ≤ compressOp D a.val
    have ha' : a.val.IsPositive := nonneg_iff_isPositive.mp ha
    rw [compressOp, toRange_eq_adjoint]
    exact nonneg_iff_isPositive.mpr (ha'.adjoint_conj (includeRange D))
  have hpos (a : A) (ha : 0 ≤ a) : 0 ≤ F a := by
    rw [hF]
    exact map_nonneg k (hEpos _ (hcompression _ (map_nonneg π ha)))
  have hleft (p : P.toStarSubalgebra) (a : A) :
      compression M q hq (π (j p * a)) =
        jC (k.symm p) * compression M q hq (π a) := by
    apply embedding_injective M q hq
    rw [map_mul, map_mul, hag, embedding_compression, embedding_compression, embedding_compression]
    have hqp := (hcomm p).eq
    have hqq := hq.isIdempotentElem.eq
    have hqpp : q * π (j p) * q = q * π (j p) := by
      rw [mul_assoc, ← hqp, ← mul_assoc, hqq]
    calc
      q * (π (j p) * π a) * q = (q * π (j p)) * (π a * q) := by simp only [mul_assoc]
      _ = (q * π (j p) * q) * (q * π a * q) := by
        symm
        calc
          (q * π (j p) * q) * (q * π a * q) =
              (q * π (j p) * (q*q)) * (π a * q) := by simp only [mul_assoc]
          _ = _ := by rw [hqq, hqpp]
  have hright (p : P.toStarSubalgebra) (a : A) :
      compression M q hq (π (a * j p)) =
        compression M q hq (π a) * jC (k.symm p) := by
    apply embedding_injective M q hq
    rw [map_mul, map_mul, hag, embedding_compression, embedding_compression, embedding_compression]
    have hqp := (hcomm p).eq
    have hqq := hq.isIdempotentElem.eq
    have hqpp : q * π (j p) * q = π (j p) * q := by
      rw [hqp, mul_assoc, hqq]
    calc
      q * (π a * π (j p)) * q = (q * π a) * (π (j p) * q) := by simp only [mul_assoc]
      _ = (q * π a * q) * (q * π (j p) * q) := by
        symm
        calc
          (q * π a * q) * (q * π (j p) * q) =
              (q * π a) * ((q*q) * π (j p) * q) := by simp only [mul_assoc]
          _ = _ := by rw [hqq, hqpp]
  have hl (p : P.toStarSubalgebra) (a : A) : F (j p * a) = p * F a := by
    rw [hF, hleft, hE.2.2.1, map_mul, StarAlgEquiv.apply_symm_apply, hF]
  have hr (p : P.toStarSubalgebra) (a : A) : F (a * j p) = F a * p := by
    rw [hF, hright, hE.2.2.2, map_mul, StarAlgEquiv.apply_symm_apply, hF]
  have hfix (p : P.toStarSubalgebra) : F (j p) = p := by
    rw [hF, ← hag, hE.2.1, StarAlgEquiv.apply_symm_apply]
  exact ⟨F, Candidate2BimoduleCP.exists_cp_of_positive_bimodule j F hpos hl hr, hfix, hl, hr⟩

end ExpectationGap.OrdinaryExpectationPullback
