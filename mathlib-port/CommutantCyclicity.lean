import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Candidate2ModularBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An algebraic separating vector for a concrete von Neumann algebra is cyclic for its
commutant. No topology or GNS construction on the abstract algebra is assumed. -/
theorem dense_commutant_orbit_of_separating (M : VonNeumannAlgebra H) (Ω : H)
    (sep : ∀ a ∈ M, a Ω = 0 → a = 0) :
    Dense ((fun a : H →L[ℂ] H => a Ω) '' Set.centralizer (M : Set (H →L[ℂ] H))) := by
  let V := M.commutant.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H Ω).toLinearMap
  let K := V.topologicalClosure
  have horb : (V : Set H) = (fun a : H →L[ℂ] H => a Ω) '' Set.centralizer (M : Set (H →L[ℂ] H)) := by
    rw [← M.coe_commutant]
    rfl
  have hΩ : Ω ∈ K := V.le_topologicalClosure ⟨1, one_mem M.commutant, rfl⟩
  have hK : K.starProjection ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff (isStarProjection_starProjection (U := K)) M).2
    intro a ha
    rw [Submodule.range_starProjection]
    change K ≤ K.comap a.toLinearMap
    have hv : V ≤ K.comap a.toLinearMap := by
      rintro _ ⟨b, hb, rfl⟩
      exact V.le_topologicalClosure ⟨a*b, mul_mem (s := M.commutant) ha hb, rfl⟩
    exact Submodule.topologicalClosure_minimal _ hv (V.isClosed_topologicalClosure.preimage a.continuous)
  have hdiff : (1 : H →L[ℂ] H) - K.starProjection = 0 := sep _ (sub_mem (one_mem M) hK) (by
    change Ω - K.starProjection Ω = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hΩ, sub_self])
  have hp := (sub_eq_zero.mp hdiff).symm
  rw [← horb]
  intro x
  change x ∈ K
  have hx := Submodule.starProjection_apply_mem K x
  rwa [hp] at hx

end Candidate2ModularBridge

#print axioms Candidate2ModularBridge.dense_commutant_orbit_of_separating
