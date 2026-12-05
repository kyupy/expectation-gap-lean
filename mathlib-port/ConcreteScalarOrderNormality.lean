import ConcretePositiveOrderNormality
import NormalJordanOrderBridge
import ScalarJordanExistence
import HermitianSymmetrization
import Mathlib.Tactic.Ring

/-!
# Signed scalar and map order-normality criteria

The Hermitian case uses ordinary norm-additive Jordan decomposition, and
only then transfers order decay to the two positive pieces. The real and
imaginary Hermitian parts reduce every bounded complex scalar functional
to that case. Bounded square-summable coefficient tests also give the
corresponding concrete ultraweak continuity criterion for maps.
-/

noncomputable section
open Filter Set
open scoped InnerProductSpace ComplexOrder Topology

namespace ExpectationGap.ConcreteScalarOrderNormality

open ConcreteVectorState ConcretePredualDuality
open Candidate2Hermitian Candidate2ScalarJordan NormalJordanOrderBridge

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- Scalar decay on decreasing effects of a specified index type. -/
def ScalarOrderDecay (M : VonNeumannAlgebra H) (ι : Type*) [Preorder ι]
    (f : M.toStarSubalgebra →L[ℂ] ℂ) : Prop :=
  ∀ a : ι → M.toStarSubalgebra, Antitone a → (∀ i, a i ≤ 1) →
    IsGLB (range a) 0 → Tendsto (fun i => f (a i)) atTop (𝓝 0)

/-- Positive order-decay is applied only after an ordinary Jordan split
and a quantitative proof of order-decay for both pieces. -/
theorem continuous_ultraweak_hermitian_of_orderDecay (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) (hf : ∀ x, f (star x) = star (f x))
    (hseq : ScalarOrderDecay M ℕ f) (hfin : ScalarOrderDecay M (Finset H) f) :
    Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => f (wotToNorm M T)) := by
  obtain ⟨p, m, hsplit, -, -, hpnear, -⟩ := exists_jordan_split_with_near_effects f hf
  have hsmall := hasSmallMassEffects_of_near_max f p.toPositiveLinearMap m.toPositiveLinearMap
    hsplit hpnear
  have hp := ConcretePositiveOrderNormality.continuous_ultraweak_of_orderDecay M p
    (fun a ha h1 hz => (tendsto_positive_pieces_of_orderDecay f p.toPositiveLinearMap
      m.toPositiveLinearMap hsplit hsmall hseq a ha h1 hz).1)
    (fun a ha h1 hz => (tendsto_positive_pieces_of_orderDecay f p.toPositiveLinearMap
      m.toPositiveLinearMap hsplit hsmall hfin a ha h1 hz).1)
  have hm := ConcretePositiveOrderNormality.continuous_ultraweak_of_orderDecay M m
    (fun a ha h1 hz => (tendsto_positive_pieces_of_orderDecay f p.toPositiveLinearMap
      m.toPositiveLinearMap hsplit hsmall hseq a ha h1 hz).2)
    (fun a ha h1 hz => (tendsto_positive_pieces_of_orderDecay f p.toPositiveLinearMap
      m.toPositiveLinearMap hsplit hsmall hfin a ha h1 hz).2)
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  have heq : (fun T : WOTCarrier M => f (wotToNorm M T)) =
      (fun T : WOTCarrier M => p (wotToNorm M T) - m (wotToNorm M T)) := funext fun T =>
    hsplit (wotToNorm M T)
  rw [heq]
  exact hp.sub hm

theorem ScalarOrderDecay.smul {ι : Type*} [Preorder ι] {M : VonNeumannAlgebra H}
    {f : M.toStarSubalgebra →L[ℂ] ℂ} (hf : ScalarOrderDecay M ι f) (z : ℂ) :
    ScalarOrderDecay M ι (z • f) := by
  intro a ha h1 hz
  simpa only [smul_apply, smul_zero] using (hf a ha h1 hz).const_smul z

theorem ScalarOrderDecay.hermitianPart {ι : Type*} [Preorder ι] {M : VonNeumannAlgebra H}
    {f : M.toStarSubalgebra →L[ℂ] ℂ} (hf : ScalarOrderDecay M ι f) :
    ScalarOrderDecay M ι (hermitianPart f) := by
  intro a ha h1 hz
  have has (i : ι) : star (a i) = a i := (IsSelfAdjoint.of_nonneg (hz.1 (mem_range_self i))).star_eq
  have ht := hf a ha h1 hz
  have hc : Tendsto (fun i => star (f (a i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, star_zero] using
      ((continuous_star : Continuous (star : ℂ → ℂ)).tendsto 0).comp ht
  simpa only [hermitianPart_apply, has, add_zero, smul_zero] using
    (ht.add hc).const_smul ((2 : ℂ)⁻¹)

private theorem hermitian_parts_sum (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) (x : M.toStarSubalgebra) :
    f x = hermitianPart f x + Complex.I * hermitianPart ((-Complex.I) • f) x := by
  simp only [hermitianPart_apply, smul_apply, smul_eq_mul,
    star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Every bounded scalar functional preserving the indicated decreasing-effect
limits is ultraweakly continuous. No initial positivity, Hermitian property,
or ultraweak continuity is required. -/
theorem continuous_ultraweak_scalar_of_orderDecay (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hseq : ScalarOrderDecay M ℕ f) (hfin : ScalarOrderDecay M (Finset H) f) :
    Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => f (wotToNorm M T)) := by
  have hR := continuous_ultraweak_hermitian_of_orderDecay M (hermitianPart f)
    (hermitianPart_map_star f) hseq.hermitianPart hfin.hermitianPart
  have hI := continuous_ultraweak_hermitian_of_orderDecay M (hermitianPart ((-Complex.I) • f))
    (hermitianPart_map_star _) (hseq.smul _).hermitianPart (hfin.smul _).hermitianPart
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  have heq : (fun T : WOTCarrier M => f (wotToNorm M T)) = (fun T : WOTCarrier M =>
      hermitianPart f (wotToNorm M T) + Complex.I * hermitianPart ((-Complex.I) • f) (wotToNorm M T)) :=
    funext (fun T => hermitian_parts_sum M f (wotToNorm M T))
  rw [heq]
  exact hR.add (hI.const_mul Complex.I)

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem summable_cost (x y : SquareSummableVectors K) :
    Summable (fun i => ‖x.val i‖ * ‖y.val i‖) := by
  refine Summable.of_norm_bounded ((x.property.add y.property).mul_left (2⁻¹ : ℝ)) (fun n => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← div_eq_inv_mul,
    le_div_iff₀ zero_lt_two]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using two_mul_le_add_sq ‖x.val n‖ ‖y.val n‖

private theorem summable_coefficients (P : VonNeumannAlgebra K) (x y : SquareSummableVectors K) :
    Summable (fun n => coefficient P (x.val n) (y.val n)) :=
  Summable.of_norm_bounded (summable_cost x y) (fun n => norm_coefficient_le P (x.val n) (y.val n))

/-- Each coefficient test in the concrete ultraweak topology is an actual bounded
complex linear functional when the algebra carries its ordinary operator norm. -/
def boundedUltraweakCoeff (P : VonNeumannAlgebra K) (x y : SquareSummableVectors K) :
    P.toStarSubalgebra →L[ℂ] ℂ := ∑' n, coefficient P (x.val n) (y.val n)

@[simp] theorem boundedUltraweakCoeff_apply (P : VonNeumannAlgebra K) (x y : SquareSummableVectors K)
    (T : WOTCarrier P) :
    boundedUltraweakCoeff P x y (wotToNorm P T) = ultraweakCoeff P x y T := by
  have hs := (ContinuousLinearMap.apply ℂ ℂ (wotToNorm P T)).hasSum
    (summable_coefficients P x y).hasSum
  exact hs.tsum_eq.symm

private theorem ultraweakCoeff_zero (P : VonNeumannAlgebra K) (x y : SquareSummableVectors K) :
    ultraweakCoeff P x y (normToWOT P 0) = 0 := by
  rw [← boundedUltraweakCoeff_apply]
  exact map_zero _

/-- Map order-decay, stated using the exact concrete ultraweak topology on
each output net, implies global ultraweak continuity of the bounded map. -/
theorem continuous_ultraweak_map_of_orderDecay (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (R : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hseq : ∀ a : ℕ → M.toStarSubalgebra, Antitone a → (∀ n, a n ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun n => normToWOT P (R (a n))) atTop
        (@nhds _ (ultraweakTopology P) (normToWOT P 0)))
    (hfin : ∀ a : Finset H → M.toStarSubalgebra, Antitone a → (∀ F, a F ≤ 1) →
      IsGLB (range a) 0 → Tendsto (fun F => normToWOT P (R (a F))) atTop
        (@nhds _ (ultraweakTopology P) (normToWOT P 0))) :
    Continuous[ultraweakTopology M, ultraweakTopology P]
      (fun T : WOTCarrier M => normToWOT P (R (wotToNorm M T))) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  apply (continuous_ultraweak_rng_iff P).mpr
  intro x y
  let f := (boundedUltraweakCoeff P x y).comp R
  have hSeq : ScalarOrderDecay M ℕ f := by
    intro a ha h1 hz
    have ht := (DecreasingEffects.tendsto_ultraweak_iff P).mp (hseq a ha h1 hz) x y
    rw [ultraweakCoeff_zero] at ht
    convert ht using 1
    funext n
    exact boundedUltraweakCoeff_apply P x y (normToWOT P (R (a n)))
  have hFin : ScalarOrderDecay M (Finset H) f := by
    intro a ha h1 hz
    have ht := (DecreasingEffects.tendsto_ultraweak_iff P).mp (hfin a ha h1 hz) x y
    rw [ultraweakCoeff_zero] at ht
    convert ht using 1
    funext F
    exact boundedUltraweakCoeff_apply P x y (normToWOT P (R (a F)))
  have hc := continuous_ultraweak_scalar_of_orderDecay M f hSeq hFin
  convert hc using 1
  funext T
  exact (boundedUltraweakCoeff_apply P x y (normToWOT P (R (wotToNorm M T)))).symm

end ExpectationGap.ConcreteScalarOrderNormality
