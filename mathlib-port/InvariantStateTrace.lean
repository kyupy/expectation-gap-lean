import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! A complex linear functional fixed by each unitary conjugation
is tracial. Positivity and normalization are independent of this step. -/

noncomputable section

namespace ExpectationGap.InvariantStateTrace

variable {A : Type*} [CStarAlgebra A]

theorem commutes_of_conjugation_invariant (φ : A →ₗ[ℂ] ℂ)
    (hφ : ∀ (u : unitary A) (x : A), φ (u.val * x * star u.val) = φ x) :
    ∀ x y : A, φ (x*y) = φ (y*x) := by
  intro x y
  have hx : x ∈ Submodule.span ℂ (unitary A : Set A) := by
    rw [CStarAlgebra.span_unitary]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro u hu
    have hright : u * star u = 1 := Unitary.mul_star_self_of_mem hu
    have he := hφ ⟨u,hu⟩ (y*u)
    change φ (u * (y * u) * star u) = φ (y*u) at he
    rwa [mul_assoc u, mul_assoc y, hright, mul_one] at he
  · simp
  · intro a b _ _ ha hb
    simp only [add_mul,mul_add,map_add,ha,hb]
  · intro c a _ ha
    simp only [smul_mul_assoc,mul_smul_comm,map_smul,ha]

end ExpectationGap.InvariantStateTrace
#print axioms ExpectationGap.InvariantStateTrace.commutes_of_conjugation_invariant
