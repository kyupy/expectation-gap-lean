import OrdinaryScalarExtension
import ConcretePredualDuality
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Extending ordinary maps to a concrete enveloping algebra

The scalar extension is a linear isometry by uniqueness. At each input,
the lifted scalar functionals give a bounded evaluation on the output
coefficient span; Hilbert-space Riesz and the bicommutant condition put
the result inside the concrete output algebra. Summing the vector
coefficients then proves genuine ultraweak continuity.
-/

noncomputable section
open scoped InnerProductSpace Topology

namespace ExpectationGap.OrdinaryMapExtension

open ConcreteVectorState ConcretePredualDuality OrdinaryScalarExtension

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra

private def pickedExtension (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra)
    (hStates : RealizesStates M π) (f : A →L[ℂ] ℂ) : M.toStarSubalgebra →L[ℂ] ℂ :=
  (exists_normal_extension M π hStates f).choose

private theorem pickedExtension_normal (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hStates : RealizesStates M π) (f : A →L[ℂ] ℂ) :
    NormalScalar M (pickedExtension M π hStates f) :=
  (exists_normal_extension M π hStates f).choose_spec.1

private theorem pickedExtension_extends (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hStates : RealizesStates M π) (f : A →L[ℂ] ℂ) :
    ExtendsScalar M π (pickedExtension M π hStates f) f :=
  (exists_normal_extension M π hStates f).choose_spec.2

/-- The unique scalar extension is a linear isometry on the full bounded dual
of the source algebra. -/
def scalarExtensionIsometry (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra)
    (hπ : Function.Injective π) (hD : WOTBallDense M π) (hStates : RealizesStates M π) :
    (A →L[ℂ] ℂ) →ₗᵢ[ℂ] (M.toStarSubalgebra →L[ℂ] ℂ) := by
  let e := pickedExtension M π hStates
  have heN f : NormalScalar M (e f) := pickedExtension_normal M π hStates f
  have heE f : ExtendsScalar M π (e f) f := pickedExtension_extends M π hStates f
  refine ⟨{ toFun := e, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro f g
    apply normal_extension_unique M π hπ hD (f + g) (heN _) (NormalScalar.add (heN f) (heN g))
      (heE _)
    intro a
    rw [add_apply, heE f a, heE g a, add_apply]
  · intro c f
    change e (c • f) = c • e f
    apply normal_extension_unique M π hπ hD (c • f) (heN _) (NormalScalar.smul (heN f) c)
      (heE _)
    intro a
    rw [smul_apply, smul_apply, heE f a]
  · intro f
    exact norm_eq_of_normal_extension M π hπ hD f _ (heN f) (heE f)

theorem scalarExtensionIsometry_normal (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π)
    (hD : WOTBallDense M π) (hStates : RealizesStates M π) (f : A →L[ℂ] ℂ) :
    NormalScalar M (scalarExtensionIsometry M π hπ hD hStates f) :=
  pickedExtension_normal M π hStates f

theorem scalarExtensionIsometry_extends (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π)
    (hD : WOTBallDense M π) (hStates : RealizesStates M π) (f : A →L[ℂ] ℂ) :
    ExtendsScalar M π (scalarExtensionIsometry M π hπ hD hStates f) f :=
  pickedExtension_extends M π hStates f

private theorem coefficient_ext (P : VonNeumannAlgebra K) {X Y : P.toStarSubalgebra}
    (h : ∀ x y : K, coefficient P x y X = coefficient P x y Y) : X = Y := by
  apply Subtype.ext
  ext x
  exact ext_inner_left ℂ (fun y => h x y)

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem summable_cost (x y : SquareSummableVectors K) :
    Summable (fun n => ‖x.val n‖ * ‖y.val n‖) := by
  refine Summable.of_norm_bounded ((x.property.add y.property).mul_left (2⁻¹ : ℝ)) (fun n => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← div_eq_inv_mul,
    le_div_iff₀ zero_lt_two]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using two_mul_le_add_sq ‖x.val n‖ ‖y.val n‖

set_option maxHeartbeats 1100000 in
/-- Extend a bounded map into any concrete von Neumann algebra. The extension
agrees exactly on represented elements, has the same operator norm, and is
genuinely ultraweakly continuous. No normality of the source map is assumed. -/
theorem exists_normal_map_extension (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π)
    (hD : WOTBallDense M π) (hStates : RealizesStates M π)
    (T : A →L[ℂ] P.toStarSubalgebra) :
    ∃ S : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      (∀ a : A, S (π a) = T a) ∧ ‖S‖ = ‖T‖ ∧
      Continuous[ultraweakTopology M, ultraweakTopology P]
        (fun Y : WOTCarrier M => normToWOT P (S (wotToNorm M Y))) := by
  let E := scalarExtensionIsometry M π hπ hD hStates
  let L : (P.toStarSubalgebra →L[ℂ] ℂ) →L[ℂ] (M.toStarSubalgebra →L[ℂ] ℂ) :=
    E.toContinuousLinearMap.comp (ContinuousLinearMap.precomp ℂ T)
  have hLN (ψ : P.toStarSubalgebra →L[ℂ] ℂ) : ‖L ψ‖ ≤ ‖ψ‖ * ‖T‖ := by
    change ‖E (ψ.comp T)‖ ≤ _
    rw [E.norm_map]
    exact ψ.opNorm_comp_le T
  have hLA (ψ : P.toStarSubalgebra →L[ℂ] ℂ) (a : A) : L ψ (π a) = ψ (T a) :=
    scalarExtensionIsometry_extends M π hπ hD hStates (ψ.comp T) a
  have hLU (ψ : P.toStarSubalgebra →L[ℂ] ℂ) : NormalScalar M (L ψ) :=
    scalarExtensionIsometry_normal M π hπ hD hStates (ψ.comp T)
  have hrep (Y : M.toStarSubalgebra) :
      ∃ U : P.toStarSubalgebra, ‖U‖ ≤ ‖T‖ * ‖Y‖ ∧
        ∀ x y : K, coefficient P x y U = L (coefficient P x y) Y := by
    let F : coefficientSpan P →ₗ[ℂ] ℂ :=
      (ContinuousLinearMap.apply ℂ ℂ Y).toLinearMap.comp (L.toLinearMap.comp (coefficientSpan P).subtype)
    have hF (x y : K) : ‖F (atom P x y)‖ ≤ (‖T‖ * ‖Y‖) * ‖x‖ * ‖y‖ := by
      change ‖L (coefficient P x y) Y‖ ≤ _
      calc
        _ ≤ ‖L (coefficient P x y)‖ * ‖Y‖ := (L (coefficient P x y)).le_opNorm Y
        _ ≤ (‖coefficient P x y‖ * ‖T‖) * ‖Y‖ :=
          mul_le_mul_of_nonneg_right (hLN _) (norm_nonneg _)
        _ ≤ ((‖x‖ * ‖y‖) * ‖T‖) * ‖Y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_coefficient_le P x y) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ac_rfl
    obtain ⟨U, hU, heval⟩ := exists_evaluation_of_atom_bound P F (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hF
    exact ⟨U, hU, fun x y => (heval (atom P x y)).symm⟩
  choose U hUN hUC using hrep
  let S₀ : M.toStarSubalgebra →ₗ[ℂ] P.toStarSubalgebra :=
    { toFun := U
      map_add' := by
        intro Y Z
        apply coefficient_ext P
        intro x y
        rw [map_add, hUC, hUC, hUC, map_add]
      map_smul' := by
        intro c Y
        apply coefficient_ext P
        intro x y
        change coefficient P x y (U (c • Y)) = coefficient P x y (c • U Y)
        rw [map_smul, hUC, hUC, map_smul] }
  let S := S₀.mkContinuous ‖T‖ hUN
  have hST (a : A) : S (π a) = T a := by
    apply coefficient_ext P
    intro x y
    exact (hUC (π a) x y).trans (hLA (coefficient P x y) a)
  have hSN : ‖S‖ = ‖T‖ := by
    refine le_antisymm (S.opNorm_le_bound (norm_nonneg T) hUN) ?_
    refine T.opNorm_le_bound (norm_nonneg S) (fun a => ?_)
    rw [← hST a, ← NonUnitalStarAlgHom.norm_map π hπ a]
    exact S.le_opNorm _
  refine ⟨S, hST, hSN, ?_⟩
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  apply (continuous_ultraweak_rng_iff P).mpr
  intro x y
  let z (n : ℕ) := coefficient P (x.val n) (y.val n)
  have hz : Summable z := Summable.of_norm_bounded (summable_cost x y)
    (fun n => norm_coefficient_le P (x.val n) (y.val n))
  let ψ := ∑' n, z n
  have hψ (Z : P.toStarSubalgebra) : ψ Z = ultraweakCoeff P x y (normToWOT P Z) :=
    ((ContinuousLinearMap.apply ℂ ℂ Z).hasSum hz.hasSum).tsum_eq.symm
  have hEq (Y : M.toStarSubalgebra) : ψ (S Y) = L ψ Y := by
    have hS : HasSum (fun n => z n (S Y)) (ψ (S Y)) :=
      (ContinuousLinearMap.apply ℂ ℂ (S Y)).hasSum hz.hasSum
    have hL : HasSum (fun n => L (z n) Y) (L ψ Y) :=
      ((ContinuousLinearMap.apply ℂ ℂ Y).comp L).hasSum hz.hasSum
    have hRewrite : (fun n => z n (S Y)) = (fun n => L (z n) Y) :=
      funext (fun n => hUC Y (x.val n) (y.val n))
    rw [hRewrite] at hS
    exact hS.unique hL
  have heq : ultraweakCoeff P x y ∘
      (fun Y : WOTCarrier M => normToWOT P (S (wotToNorm M Y))) =
      (fun Y : WOTCarrier M => L ψ (wotToNorm M Y)) :=
    funext fun Y => (hψ (S (wotToNorm M Y))).symm.trans (hEq (wotToNorm M Y))
  rw [heq]
  exact hLU ψ

end ExpectationGap.OrdinaryMapExtension
