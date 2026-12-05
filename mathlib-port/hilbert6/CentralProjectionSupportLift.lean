import CentralCarrierCornerLift
import CentralCarrierCoverRow
import CentralProjectionAssembly

/-! # A global normal expectation from local expected corners
In every nonzero central residual, the available corner may be noncentral.
Amplify along its concrete central carrier; then the maximal-family gluing
theorem applies. In particular no sigma-finiteness is imposed on the join. -/

noncomputable section
namespace ExpectationGap.CarrierGlobalAssembly

open Candidate2AlgebraCorner Candidate2FiniteBranch CentralProjectionAssembly
open CarrierAmplification CarrierLift CentralSupport ConcreteVectorState Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem central_laws {A D : Type*} [CStarAlgebra A] [CStarAlgebra D]
    (j : D →⋆ₐ[ℂ] A) (z : D) (hz : z*z = z) (hc : ∀ a, z*a = a*z)
    (T : A →L[ℂ] D) (hs : ∀ X, z*T X = T X)
    (h : ∀ a, z*a*z = a → T (j a) = a ∧
      (∀ X, T (j a*X) = a*T X) ∧ (∀ X, T (X*j a) = T X*a)) :
    (∀ a, T (j a) = z*a) ∧ (∀ a X, T (j a*X) = a*T X) ∧
      (∀ a X, T (X*j a) = T X*a) := by
  have hzs : z*z*z = z := by rw [hz, hz]
  have hsr (X : A) : T X*z = T X := (hc (T X)).symm.trans (hs X)
  have hzl (X : A) : T (j z*X) = T X := ((h z hzs).2.1 X).trans (hs X)
  have hzr (X : A) : T (X*j z) = T X := ((h z hzs).2.2 X).trans (hsr X)
  have hza (a : D) : z*(z*a)*z = z*a := by
    calc
      _ = z*z*(a*z) := by simp only [mul_assoc]
      _ = z*(z*a) := by rw [hz, ← hc]
      _ = z*a := by rw [← mul_assoc, hz]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    calc
      _ = T (j z * j a) := (hzl (j a)).symm
      _ = z*a := by rw [← map_mul]; exact (h _ (hza a)).1
  · intro a X
    calc
      _ = T (j z * (j a * X)) := (hzl _).symm
      _ = T (j (z*a) * X) := by rw [map_mul j, mul_assoc]
      _ = (z*a) * T X := (h _ (hza a)).2.1 X
      _ = a * T X := by rw [hc a, mul_assoc, hs]
  · intro a X
    calc
      _ = T ((X * j a) * j z) := (hzr _).symm
      _ = T (X * j (z*a)) := by rw [hc a, map_mul j, mul_assoc]
      _ = T X * (z*a) := (h _ (hza a)).2.2 X
      _ = T X * a := by rw [← mul_assoc, hsr]

/-- Convert a genuine expectation between projection-range concrete algebras
to the ambient supported object required by central-family gluing.
Centrality is required only in P, not for the image j(z) in M. -/
theorem supported_of_central_corner (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
    (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hc : ∀ a, z*a = a*z)
    (E : (corner M (j z) (hz.map j)).toStarSubalgebra →L[ℂ] (corner P z hz).toStarSubalgebra)
    (hE : IsExpectation (inducedCorner M P j z hz) E)
    (hn : NormalMap (corner M (j z) (hz.map j)) (corner P z hz) E) :
    Nonempty (SupportedExpectation M P j z) := by
  let T := upperLift M P j z hz E
  have hs (X : M.toStarSubalgebra) : z * T X = T X := by
    let b := E (compression M (j z) (hz.map j) X)
    change z * embedding P z hz b = embedding P z hz b
    exact (congrArg (· * embedding P z hz b) (embedding_unit P z hz).symm).trans
      ((map_mul (embedding P z hz) 1 b).symm.trans (congrArg (embedding P z hz) (one_mul b)))
  have h := central_laws j z hz.isIdempotentElem.eq hc T hs
    (upperLift_laws M P j z hz _ (inducedCorner_embed M P j z hz) E hE)
  obtain ⟨Ec, he⟩ := hE.1
  refine ⟨⟨T, upperLift_normal M P j z hz E hn, ?_, hs, h.1, h.2.1, h.2.2⟩⟩
  intro X hX
  have hcomp := compression_nonneg M (j z) (hz.map j) hX
  have hcp := map_nonneg Ec hcomp
  change 0 ≤ embedding P z hz (E (compression M (j z) (hz.map j) X))
  exact map_nonneg _ ((LinearMap.congr_fun he _) ▸ hcp)

end ExpectationGap.CarrierGlobalAssembly
#print axioms ExpectationGap.CarrierGlobalAssembly.supported_of_central_corner
