import FiniteBranchAssembly

/-! Transport a verified normal expectation along commuting star-algebra
equivalences. Normality of the two maps used in the transport is kept
explicit; no norm-isomorphism is assumed automatically normal. -/

noncomputable section
open ContinuousLinearMap

namespace ExpectationGap.NormalExpectationTransport

open Candidate2FiniteBranch ConcreteVectorState Statement
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 650000

variable {H K L J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

variable (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
  (P : VonNeumannAlgebra L) (Q : VonNeumannAlgebra J)
  (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
  (k : Q.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

local notation "A" => M.toStarSubalgebra
local notation "B" => N.toStarSubalgebra
local notation "C" => P.toStarSubalgebra
local notation "D" => Q.toStarSubalgebra

/-- Move the source and range of a normal expectation at once; this is
used to flatten projections in both algebras of a nested inclusion. -/
theorem exists_transport_normal_expectation
    (s : A ≃⋆ₐ[ℂ] B) (t : C ≃⋆ₐ[ℂ] D)
    (hs : NormalMap N M s.symm) (ht : NormalMap P Q t)
    (hcomm : ∀ a, s (j a) = k (t a))
    (E : A →L[ℂ] C) (hE : IsExpectation j E) (hEn : NormalMap M P E) :
    ∃ F : B →L[ℂ] D, IsExpectation k F ∧ NormalMap N Q F := by
  let S := boundedInclusion s.symm.toStarAlgHom s.symm.injective
  let T := boundedInclusion t.toStarAlgHom t.injective
  let F := T.comp (E.comp S)
  have hFn : NormalMap N Q F := ht.comp (hEn.comp hs)
  have hjinv (b : D) : s.symm (k b) = j (t.symm b) := by
    exact s.injective (calc
      s (s.symm (k b)) = k b := s.apply_symm_apply (k b)
      _ = k (t (t.symm b)) := congrArg k (t.apply_symm_apply b).symm
      _ = s (j (t.symm b)) := (hcomm (t.symm b)).symm)
  have hfix (b : D) : F (k b) = b := by
    change t (E (s.symm (k b))) = b
    rw [hjinv, hE.2.1, StarAlgEquiv.apply_symm_apply]
  have hL (b : D) (x : B) : F (k b * x) = b * F x := by
    change t (E (s.symm (k b * x))) = b * t (E (s.symm x))
    rw [map_mul, hjinv, hE.2.2.1, map_mul, StarAlgEquiv.apply_symm_apply]
  have hR (b : D) (x : B) : F (x * k b) = F x * b := by
    change t (E (s.symm (x * k b))) = t (E (s.symm x)) * b
    rw [map_mul, hjinv, hE.2.2.2, map_mul, StarAlgEquiv.apply_symm_apply]
  obtain ⟨Ecp, hEcp⟩ := hE.1
  have hpos (x : B) (hx : 0 ≤ x) : 0 ≤ F x := by
    change 0 ≤ t (E (s.symm x))
    apply map_nonneg t
    have h : 0 ≤ Ecp (s.symm x) := map_nonneg Ecp (map_nonneg s.symm hx)
    rw [show Ecp (s.symm x) = E (s.symm x) from LinearMap.congr_fun hEcp _] at h
    exact h
  exact ⟨F, ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule k F hpos hL hR, hfix, hL, hR⟩, hFn⟩

end ExpectationGap.NormalExpectationTransport
