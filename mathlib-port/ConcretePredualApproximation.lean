import ConcretePredualDuality
import Mathlib.Tactic.Ring

/-!
# Approximation by finite vector coefficients from mixed bounds

The algebraic complex Hahn–Banach theorem on the graph of the finite family
of Hilbert-space tests separates a small operator-norm error from finitely
many vector coefficients. This supplies the approximation step without
positivity assumptions and without assuming an abstract concrete predual.
-/

noncomputable section
open scoped InnerProductSpace

namespace ExpectationGap.ConcretePredualApproximation

open ConcretePredualDuality

private def graphSeminorm {E H I : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup H] [NormedSpace ℂ H] [Fintype I]
    (η κ : ℝ) (hη : 0 ≤ η) (hκ : 0 ≤ κ) : Seminorm ℂ (E × (I → H)) := by
  refine Seminorm.ofSMulLE (fun z => η * ‖z.1‖ + κ * ∑ i, ‖z.2 i‖) ?_ ?_ ?_
  · simp
  · intro x y
    change η * ‖x.1 + y.1‖ + κ * (∑ i, ‖x.2 i + y.2 i‖) ≤ _
    calc
      _ ≤ η * (‖x.1‖ + ‖y.1‖) + κ * (∑ i, (‖x.2 i‖ + ‖y.2 i‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_add_le x.1 y.1) hη)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => norm_add_le (x.2 i) (y.2 i))) hκ)
      _ = _ := by rw [Finset.sum_add_distrib, mul_add, mul_add]; ac_rfl
  · intro c z
    change η * ‖c • z.1‖ + κ * (∑ i, ‖c • z.2 i‖) ≤
      ‖c‖ * (η * ‖z.1‖ + κ * (∑ i, ‖z.2 i‖))
    simp only [norm_smul, ← Finset.mul_sum]
    exact le_of_eq (by ring)

set_option maxHeartbeats 900000 in
/-- A mixed bound gives a finite Riesz-coefficient approximant and an error
bounded by the specified multiple of the original norm. The Hilbert-space
tests only need to be algebraically linear. -/
theorem exists_inner_approximation_of_mixed_bound
    {E H I : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I]
    (f : E →ₗ[ℂ] ℂ) (test : I → E →ₗ[ℂ] H) {η κ : ℝ}
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hbound : ∀ x, ‖f x‖ ≤ η * ‖x‖ + κ * ∑ i, ‖test i x‖) :
    ∃ y : I → H, ∀ x, ‖f x - ∑ i, ⟪y i, test i x⟫_ℂ‖ ≤ η * ‖x‖ := by
  classical
  let J : E →ₗ[ℂ] E × (I → H) := LinearMap.id.prod (LinearMap.pi test)
  have hJ : Function.Injective J := by
    intro x y hxy
    exact congrArg Prod.fst hxy
  let p : Seminorm ℂ (E × (I → H)) := graphSeminorm η κ hη hκ
  have p_apply (x : E) (v : I → H) : p (x, v) = η * ‖x‖ + κ * ∑ i : I, ‖v i‖ := rfl
  let S := J.range
  let Egraph : E ≃ₗ[ℂ] S := LinearEquiv.ofInjective J hJ
  let χ : S →ₗ[ℂ] ℂ := f.comp Egraph.symm.toLinearMap
  have hχ (z : S) : ‖χ z‖ ≤ p z.val := by
    obtain ⟨x, rfl⟩ := Egraph.surjective z
    change ‖f (Egraph.symm (Egraph x))‖ ≤ p (x, fun i => test i x)
    rw [Egraph.symm_apply_apply]
    exact hbound x
  obtain ⟨φ, hφ, hφ_bound⟩ := Module.Dual.exists_extension_of_le_seminorm S χ (p := p) hχ
  have hφeval (x : E) : φ (x, fun i => test i x) = f x := by
    change φ (Egraph x).val = _
    rw [hφ (Egraph x)]
    change f (Egraph.symm (Egraph x)) = f x
    rw [Egraph.symm_apply_apply]
  let ψ₀ (i : I) : H →ₗ[ℂ] ℂ := φ.comp
    ((LinearMap.inr ℂ E (I → H)).comp (LinearMap.single ℂ (fun _ : I => H) i))
  have hψ (i : I) (v : H) : ‖ψ₀ i v‖ ≤ κ * ‖v‖ := by
    have hv := hφ_bound (0, (Pi.single i v : I → H))
    rw [p_apply] at hv
    change ‖φ (0, (Pi.single i v : I → H))‖ ≤ _
    simpa [Pi.single_apply, apply_ite] using hv
  let ψ (i : I) : H →L[ℂ] ℂ := (ψ₀ i).mkContinuous κ (hψ i)
  let y (i : I) : H := (InnerProductSpace.toDual ℂ H).symm (ψ i)
  have hy (i : I) (v : H) : ⟪y i, v⟫_ℂ = φ (0, Pi.single i v) :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨y, fun x => ?_⟩
  have hsplit : (x, fun i => test i x) =
      (x, (0 : I → H)) + ∑ i, ((0 : E), Pi.single i (test i x)) := by
    refine Prod.ext (by simp [Prod.fst_add, Prod.fst_sum]) ?_
    funext j
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.zero_apply, zero_add,
      Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  simp_rw [hy]
  rw [← hφeval x, hsplit, map_add, map_sum, add_sub_cancel_right]
  have herr := hφ_bound (x, 0)
  rw [p_apply] at herr
  simpa using herr

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A mixed bound by finitely many represented vector images gives an operator-norm
approximant in the span of the restricted vector coefficients. -/
theorem exists_coefficient_norm_approximation (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) {I : Type*} [Fintype I]
    (x : I → H) {η κ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hf : ∀ T : M.toStarSubalgebra,
      ‖f T‖ ≤ η * ‖T‖ + κ * ∑ i, ‖T.val (x i)‖) :
    ∃ g : coefficientSpan M, ‖f - g.val‖ ≤ η := by
  let test (i : I) : M.toStarSubalgebra →ₗ[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H (x i)).toLinearMap.comp M.toStarSubalgebra.subtype.toLinearMap
  obtain ⟨y, hy⟩ := exists_inner_approximation_of_mixed_bound f.toLinearMap test hη hκ hf
  let g : coefficientSpan M := ∑ i, atom M (x i) (y i)
  refine ⟨g, (f - g.val).opNorm_le_bound hη (fun T => ?_)⟩
  let ev : coefficientSpan M →ₗ[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ T).toLinearMap.comp (coefficientSpan M).subtype
  change ‖f T - ev (∑ i, atom M (x i) (y i))‖ ≤ η * ‖T‖
  rw [map_sum]
  exact hy T

/-- Mixed bounds with arbitrarily small norm term suffice for norm closure in
the finite coefficient span. The finite test vectors may vary with the error. -/
theorem mem_closure_of_mixed_bounds (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : ∀ η > 0, ∃ (n : ℕ) (x : Fin n → H) (κ : ℝ), 0 ≤ κ ∧
      ∀ T : M.toStarSubalgebra, ‖f T‖ ≤ η * ‖T‖ + κ * ∑ i, ‖T.val (x i)‖) :
    f ∈ closure (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ)) := by
  apply (Metric.mem_closure_iff (a := f)
    (s := (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ)))).mpr
  intro ε hε
  obtain ⟨n, x, κ, hκ, hx⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨g, hg⟩ := exists_coefficient_norm_approximation M f x (half_pos hε).le hκ hx
  refine ⟨g.val, g.property, ?_⟩
  rw [dist_eq_norm f g.val]
  exact hg.trans_lt (half_lt_self hε)

end ExpectationGap.ConcretePredualApproximation
