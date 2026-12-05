import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Weak-operator compactness for actual operator-norm balls

The target is an arbitrary real or complex Hilbert space. No separability or
dimension hypothesis is made. Each vector is first tested using the Riesz
map into the weak-star dual; Banach–Alaoglu gives a weak-star ultralimit.
The coordinate limits are conjugate-linear, hence represent a bounded linear
operator with the same norm bound. The result also applies to the closed
ball of a concrete complex von Neumann algebra via its double commutant.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace ExpectationGapWOT

universe u

variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private def row (A : E →WOT[𝕜] H) : E →ₗ⋆[𝕜] WeakDual 𝕜 H :=
  StrongDual.toWeakDual.toLinearMap.comp
    ((InnerProductSpace.toDual 𝕜 H).toLinearEquiv.toLinearMap.comp A.toCLM.toLinearMap)

/-- The closed ball about zero in the genuine operator norm is WOT compact. -/
theorem isCompact_opNorm_le (r : ℝ) :
    IsCompact {A : E →WOT[𝕜] H | ‖A.toCLM‖ ≤ r} := by
  classical
  by_cases hr : 0 ≤ r
  · rw [isCompact_iff_ultrafilter_le_nhds']
    intro U hU
    have hrow (x : E) : ∃ g : WeakDual 𝕜 H, ‖g.toStrongDual‖ ≤ r * ‖x‖ ∧
        Tendsto (fun A : E →WOT[𝕜] H => row A x) (U : Filter _) (𝓝 g) := by
      let S : Set (WeakDual 𝕜 H) := WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual 𝕜 H) (r * ‖x‖)
      have hS : S ∈ Ultrafilter.map (fun A : E →WOT[𝕜] H => row A x) U := by
        apply Ultrafilter.mem_map.mpr
        change _ ∈ (U : Filter (E →WOT[𝕜] H))
        refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr hU) fun A hA => ?_
        change (InnerProductSpace.toDual 𝕜 H (A x)) ∈ Metric.closedBall 0 (r * ‖x‖)
        simpa [mem_closedBall_iff_norm] using A.toCLM.le_of_opNorm_le hA x
      obtain ⟨g, hg, hlim⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 H)
        (r * ‖x‖)).ultrafilter_le_nhds' _ hS
      exact ⟨g, by simpa [mem_closedBall_iff_norm] using hg, hlim⟩
    choose g hg hlim using hrow
    let B : E →ₗ⋆[𝕜] WeakDual 𝕜 H :=
      linearMapOfTendsto g row (tendsto_pi_nhds.mpr hlim)
    let L : E →ₗ[𝕜] H :=
      (InnerProductSpace.toDual 𝕜 H).symm.toLinearEquiv.toLinearMap.comp
        (WeakDual.toStrongDual.toLinearMap.comp B)
    have hL (x : E) : ‖L x‖ ≤ r * ‖x‖ := by
      change ‖(InnerProductSpace.toDual 𝕜 H).symm ((g x).toStrongDual)‖ ≤ _
      simpa only [LinearIsometryEquiv.norm_map] using hg x
    let A : E →WOT[𝕜] H := .ofCLM (L.mkContinuous r hL)
    refine ⟨A, L.mkContinuous_norm_le hr hL, ?_⟩
    apply (ContinuousLinearMapWOT.le_nhds_iff_forall_inner_apply_le_nhds).mpr
    intro x y
    have hxy : Tendsto (fun T : E →WOT[𝕜] H => ⟪T x, y⟫_𝕜) (U : Filter _)
        (𝓝 ((g x) y)) :=
      ((WeakDual.eval_continuous y).tendsto _).comp (hlim x)
    have repr : ⟪A x, y⟫_𝕜 = g x y := InnerProductSpace.toDual_symm_apply
    have hc := (RCLike.continuous_conj.tendsto _).comp hxy
    change Tendsto (fun T : E →WOT[𝕜] H => ⟪y, T x⟫_𝕜) (U : Filter _) (𝓝 ⟪y, A x⟫_𝕜)
    simpa only [Function.comp_def, ← repr, inner_conj_symm] using hc
  · have he : {A : E →WOT[𝕜] H | ‖A.toCLM‖ ≤ r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun A h => hr ((norm_nonneg _).trans h)
    rw [he]
    exact isCompact_empty

/-- Translation gives compactness for a ball about any bounded operator. -/
theorem isCompact_opNorm_dist_le (T₀ : E →WOT[𝕜] H) (r : ℝ) :
    IsCompact {T : E →WOT[𝕜] H | ‖T.toCLM - T₀.toCLM‖ ≤ r} := by
  have h := (isCompact_opNorm_le (𝕜 := 𝕜) (E := E) (H := H) r).image
    (continuous_id.add_const T₀)
  convert h using 1
  ext T
  constructor
  · intro hT
    exact ⟨T - T₀, hT, sub_add_cancel _ _⟩
  · rintro ⟨A, hA, rfl⟩
    simpa using hA

/-- Every absolutely summable vector-coefficient functional is continuous
on an operator-norm ball equipped with WOT, even when it is not WOT
continuous on all operators. -/
theorem continuousOn_tsum_coefficients {ι : Type*} (x : ι → E) (y : ι → H)
    (hs : Summable fun i => ‖x i‖ * ‖y i‖) (r : ℝ) :
    ContinuousOn (fun T : E →WOT[𝕜] H => ∑' i, ⟪y i, T (x i)⟫_𝕜) {T | ‖T.toCLM‖ ≤ r} := by
  apply continuousOn_tsum (u := fun i => r * (‖x i‖ * ‖y i‖))
  · intro i
    exact (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (x i) (y i)).continuousOn
  · exact hs.mul_left r
  · intro i T hT
    calc
      ‖⟪y i, T (x i)⟫_𝕜‖ ≤ ‖y i‖ * ‖T (x i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y i‖ * (r * ‖x i‖) :=
        mul_le_mul_of_nonneg_left (T.toCLM.le_of_opNorm_le hT (x i)) (norm_nonneg _)
      _ = r * (‖x i‖ * ‖y i‖) := by ac_rfl

/-- For an eventually operator-norm-bounded family, WOT convergence is
equivalent to convergence of every absolutely summable vector functional.
The uniform bound pertains to the family, not to its proposed limit. -/
theorem tendsto_iff_tsum_coefficients_of_bounded {α : Type*} {l : Filter α}
    {F : α → E →WOT[𝕜] H} {A : E →WOT[𝕜] H} {r : ℝ}
    (hF : ∀ᶠ a in l, ‖(F a).toCLM‖ ≤ r) :
    Tendsto F l (𝓝 A) ↔
      ∀ (ι : Type u) (x : ι → E) (y : ι → H), (Summable fun i => ‖x i‖ * ‖y i‖) →
        Tendsto (fun a => ∑' i, ⟪y i, F a (x i)⟫_𝕜) l (𝓝 (∑' i, ⟪y i, A (x i)⟫_𝕜)) := by
  constructor
  · intro h ι x y hxy
    let R := max r ‖A.toCLM‖
    have hmem : ∀ᶠ a in l, ‖(F a).toCLM‖ ≤ R :=
      hF.mono fun _ ha => ha.trans (le_max_left _ _)
    have ht : Tendsto F l (𝓝[{T : E →WOT[𝕜] H | ‖T.toCLM‖ ≤ R}] A) :=
      tendsto_nhdsWithin_iff.mpr ⟨h, hmem⟩
    exact ((continuousOn_tsum_coefficients x y hxy R) A (le_max_right r ‖A.toCLM‖)).tendsto.comp ht
  · intro h
    refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y => ?_
    simpa using h PUnit.{u + 1} (fun _ => x) (fun _ => y) (hasSum_fintype _).summable

section VonNeumann

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The commutant of any family of bounded operators is WOT closed. -/
theorem isClosed_commutant (s : Set (K →L[ℂ] K)) :
    IsClosed {T : K →WOT[ℂ] K | T.toCLM ∈ Set.centralizer s} := by
  have he : {T : K →WOT[ℂ] K | T.toCLM ∈ Set.centralizer s} =
      Set.centralizer (ContinuousLinearMapWOT.ofCLM '' s) := by
    ext T
    constructor
    · intro h
      rintro _ ⟨a, ha, rfl⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      exact h a ha
    · intro h a ha
      exact congrArg ContinuousLinearMapWOT.toCLM
        (h (ContinuousLinearMapWOT.ofCLM a) ⟨a, ha, rfl⟩)
  rw [he]
  exact Set.isClosed_centralizer _

variable [CompleteSpace K]

/-- Mathlib's actual bundled double-commutant algebra is WOT closed. This
uses only the closedness of a commutant, not the bicommutant theorem. -/
theorem isClosed_vonNeumann (M : VonNeumannAlgebra K) :
    IsClosed {T : K →WOT[ℂ] K | T.toCLM ∈ M} := by
  change IsClosed {T : K →WOT[ℂ] K | T.toCLM ∈ (M : Set (K →L[ℂ] K))}
  rw [← M.centralizer_centralizer]
  exact isClosed_commutant _

/-- An operator-norm ball cut out in a concrete von Neumann algebra is WOT
compact in the ambient space. Its center need not belong to the algebra. -/
theorem isCompact_vonNeumann_ball (M : VonNeumannAlgebra K) (T₀ : K →WOT[ℂ] K) (r : ℝ) :
    IsCompact {T : K →WOT[ℂ] K | T.toCLM ∈ M ∧ ‖T.toCLM - T₀.toCLM‖ ≤ r} :=
  (isCompact_opNorm_dist_le T₀ r).inter_left (isClosed_vonNeumann M)

/-- The positive cone for the actual Loewner order is WOT closed. -/
theorem isClosed_nonnegative : IsClosed {T : K →WOT[ℂ] K | 0 ≤ T.toCLM} := by
  have hc (x : K) : Continuous fun T : K →WOT[ℂ] K => ⟪T x, x⟫_ℂ := by
    have h := ContinuousLinearMapWOT.continuous_inner_apply
      (𝕜 := ℂ) (E := K) (F := K) continuous_id x x
    simpa only [Function.comp_def, inner_conj_symm, id_eq] using RCLike.continuous_conj.comp h
  simp only [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex,
    ContinuousLinearMapWOT.toCLM_apply, Set.ofPred_forall]
  refine isClosed_iInter fun x => ?_
  have hre := Complex.continuous_re.comp (hc x)
  exact (isClosed_eq (Complex.continuous_ofReal.comp hre) (hc x)).inter
    (isClosed_le continuous_const hre)

/-- The concrete positive order interval up to any operator is WOT compact.
No assumption on the bound is needed: a nonpositive upper bound may give
an empty interval. -/
theorem isCompact_vonNeumann_Icc_zero (M : VonNeumannAlgebra K) (b : K →L[ℂ] K) :
    IsCompact {T : K →WOT[ℂ] K | T.toCLM ∈ M ∧ 0 ≤ T.toCLM ∧ T.toCLM ≤ b} := by
  have hu : IsClosed {T : K →WOT[ℂ] K | T.toCLM ≤ b} := by
    have hc : Continuous fun T : K →WOT[ℂ] K => ContinuousLinearMapWOT.ofCLM b - T :=
      continuous_const.sub continuous_id
    convert (isClosed_nonnegative (K := K)).preimage hc using 1
    ext T
    change T.toCLM ≤ b ↔ 0 ≤ b - T.toCLM
    exact sub_nonneg.symm
  have hclosed := (isClosed_vonNeumann M).inter ((isClosed_nonnegative (K := K)).inter hu)
  refine (isCompact_opNorm_le (𝕜 := ℂ) (E := K) (H := K) ‖b‖).of_isClosed_subset hclosed ?_
  intro T hT
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hT.2.2 hT.2.1

/-- A concrete summable vector functional attains its real maximum on the
effect interval of a von Neumann algebra. -/
theorem exists_maximizing_effect {ι : Type*} (M : VonNeumannAlgebra K) (x y : ι → K)
    (hs : Summable fun i => ‖x i‖ * ‖y i‖) :
    ∃ e : K →WOT[ℂ] K, e.toCLM ∈ M ∧ 0 ≤ e.toCLM ∧ e.toCLM ≤ 1 ∧
      ∀ T : K →WOT[ℂ] K, T.toCLM ∈ M → 0 ≤ T.toCLM → T.toCLM ≤ 1 →
        (∑' i, ⟪y i, T (x i)⟫_ℂ).re ≤ (∑' i, ⟪y i, e (x i)⟫_ℂ).re := by
  let S := {T : K →WOT[ℂ] K | T.toCLM ∈ M ∧ 0 ≤ T.toCLM ∧ T.toCLM ≤ 1}
  have hS : IsCompact S := isCompact_vonNeumann_Icc_zero M 1
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  have hsub : S ⊆ {T : K →WOT[ℂ] K | ‖T.toCLM‖ ≤ ‖(1 : K →L[ℂ] K)‖} := fun _ h =>
    CStarAlgebra.norm_le_norm_of_le_of_nonneg h.2.2 h.2.1
  have hc := (continuousOn_tsum_coefficients x y hs ‖(1 : K →L[ℂ] K)‖).mono hsub
  obtain ⟨e, he, hmax⟩ := hS.exists_isMaxOn hne (Complex.continuous_re.comp_continuousOn hc)
  exact ⟨e, he.1, he.2.1, he.2.2, fun T hM h₀ h₁ => hmax ⟨hM, h₀, h₁⟩⟩

end VonNeumann

end ExpectationGapWOT
