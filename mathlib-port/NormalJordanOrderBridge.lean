import ConjugatedEffectOrder
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-!
# Order continuity of the positive pieces of a tightly split functional

The positive decomposition is an explicit hypothesis. A nearly maximizing
effect has a small loss on the two positive pieces. Cauchy–Schwarz controls
the difference between the positive observation and its compression,
uniformly over effects. Compression preserves the descending zero infimum.
This does not invoke or assert the theorem that positive order-normal
functionals are ultraweakly continuous.
-/

noncomputable section

open Filter
open scoped ComplexOrder Topology

namespace ExpectationGap.NormalJordanOrderBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
private theorem norm_positive_mono (p : A →ₚ[ℂ] ℂ) {x y : A}
    (hx : 0 ≤ x) (hxy : x ≤ y) : ‖p x‖ ≤ ‖p y‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg (p.monotone' hxy) (p.map_nonneg hx)

private theorem square_le_effect {a : A} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : a * a ≤ a :=
  CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha0
    ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).2 ha1)

private theorem compress_le_effect {a x : A} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx1 : x ≤ 1) :
    a * x * a ≤ a := by
  calc
    _ ≤ a * 1 * a := (IsSelfAdjoint.of_nonneg ha0).conjugate_le_conjugate hx1
    _ = a * a := by rw [mul_one]
    _ ≤ a := square_le_effect ha0 ha1

/-- A uniform quantitative form of compression for a positive functional. -/
theorem norm_positive_sub_compress_le (p : A →ₚ[ℂ] ℂ) (x e : A)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ‖p x - p (e * x * e)‖ ≤ 2 * (Real.sqrt ‖p (1 - e)‖ * Real.sqrt ‖p 1‖) := by
  let c := 1 - e
  have hc0 : 0 ≤ c := sub_nonneg.mpr he1
  have hc1 : c ≤ 1 := sub_le_self _ he0
  have hcS : star c = c := (IsSelfAdjoint.of_nonneg hc0).star_eq
  have hxS : star x = x := (IsSelfAdjoint.of_nonneg hx0).star_eq
  have heS : star e = e := (IsSelfAdjoint.of_nonneg he0).star_eq
  have hcc : star c * c ≤ c := by rw [hcS]; exact square_le_effect hc0 hc1
  have hxx : star x * x ≤ 1 := by rw [hxS]; exact (square_le_effect hx0 hx1).trans hx1
  have hxe : star (x * e) * (x * e) ≤ 1 := by
    calc
      _ = e * (x * x) * e := by rw [star_mul, hxS, heS]; simp only [mul_assoc]
      _ ≤ e := compress_le_effect he0 he1 (by simpa only [hxS] using hxx)
      _ ≤ 1 := he1
  have hpcc := norm_positive_mono p (star_mul_self_nonneg c) hcc
  have hpxx := norm_positive_mono p (star_mul_self_nonneg x) hxx
  have hpxe := norm_positive_mono p (star_mul_self_nonneg (x * e)) hxe
  have hl : ‖p (c * x)‖ ≤ Real.sqrt ‖p c‖ * Real.sqrt ‖p 1‖ := by
    calc
      _ = ‖p (star c * x)‖ := by rw [hcS]
      _ ≤ Real.sqrt ‖p (star c * c)‖ * Real.sqrt ‖p (star x * x)‖ :=
        PositiveLinearMap.norm_map_star_mul_le p c x
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hpcc) (Real.sqrt_le_sqrt hpxx)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : ‖p (e * x * c)‖ ≤ Real.sqrt ‖p c‖ * Real.sqrt ‖p 1‖ := by
    calc
      _ = ‖p (star (x * e) * c)‖ := by rw [star_mul, heS, hxS]
      _ ≤ Real.sqrt ‖p (star (x * e) * (x * e))‖ * Real.sqrt ‖p (star c * c)‖ :=
        PositiveLinearMap.norm_map_star_mul_le p (x * e) c
      _ ≤ Real.sqrt ‖p 1‖ * Real.sqrt ‖p c‖ :=
        mul_le_mul (Real.sqrt_le_sqrt hpxe) (Real.sqrt_le_sqrt hpcc)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have hdecomp : x - e * x * e = c * x + e * x * c := by
    dsimp only [c]
    simp only [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [← map_sub, hdecomp, map_add]
  calc
    _ ≤ ‖p (c * x)‖ + ‖p (e * x * c)‖ := norm_add_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hl hr

/-- The two lost positive masses at an effect equal the gap to the top
of the positive part. This justifies the near-maximizing-effect hypothesis
directly from approximation of that top. -/
theorem norm_mass_gap (f : A →L[ℂ] ℂ) (p m : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x, f x = p x - m x) (e : A) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ‖p (1 - e)‖ + ‖m e‖ = (p 1).re - (f e).re := by
  have hp : ‖p (1 - e)‖ = (p (1 - e)).re := by
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (Complex.norm_of_nonneg' (p.map_nonneg (sub_nonneg.mpr he1)))
  have hm : ‖m e‖ = (m e).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.norm_of_nonneg' (m.map_nonneg he0))
  rw [hp, hm, map_sub, hsplit, Complex.sub_re, Complex.sub_re]
  ring

/-- Relate the positive observation at an arbitrary effect to its signed
observation after compression by a nearly maximizing effect. -/
theorem norm_positive_le_compression (f : A →L[ℂ] ℂ) (p m : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x, f x = p x - m x) (x e : A)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ‖p x‖ ≤ ‖f (e * x * e)‖ + ‖m e‖ + 2 * (Real.sqrt ‖p (1 - e)‖ * Real.sqrt ‖p 1‖) := by
  let y := e * x * e
  have hy0 : 0 ≤ y := by
    simpa only [(IsSelfAdjoint.of_nonneg he0).star_eq] using star_right_conjugate_nonneg hx0 e
  have hye : y ≤ e := compress_le_effect he0 he1 hx1
  have hmy : ‖m y‖ ≤ ‖m e‖ := norm_positive_mono m hy0 hye
  have hpy : p y = f y + m y := sub_eq_iff_eq_add.mp ((hsplit y).symm)
  have hnormpy : ‖p y‖ ≤ ‖f y‖ + ‖m e‖ := by
    rw [hpy]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hmy)
  calc
    _ ≤ ‖p x - p y‖ + ‖p y‖ := by simpa only [sub_add_cancel] using norm_add_le (p x - p y) (p y)
    _ ≤ (2 * (Real.sqrt ‖p (1 - e)‖ * Real.sqrt ‖p 1‖)) + (‖f y‖ + ‖m e‖) :=
      add_le_add (norm_positive_sub_compress_le p x e hx0 hx1 he0 he1) hnormpy
    _ = _ := add_comm _ _

/-- What is needed from a tight Jordan split: some effects make the sum of
the missed positive mass and the included negative mass arbitrarily small. -/
def HasSmallMassEffects (p m : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ e : A, 0 ≤ e ∧ e ≤ 1 ∧ ‖p (1 - e)‖ + ‖m e‖ ≤ δ

theorem hasSmallMassEffects_of_near_max (f : A →L[ℂ] ℂ) (p m : A →ₚ[ℂ] ℂ)
    (hsplit : ∀ x, f x = p x - m x)
    (hnear : ∀ δ : ℝ, 0 < δ → ∃ e : A, 0 ≤ e ∧ e ≤ 1 ∧ (p 1).re - δ < (f e).re) :
    HasSmallMassEffects p m := by
  intro δ hδ
  obtain ⟨e, he0, he1, he⟩ := hnear δ hδ
  refine ⟨e, he0, he1, ?_⟩
  rw [norm_mass_gap f p m hsplit e he0 he1]
  linarith

/-- Given a tight positive split, order-normality of the signed functional
forces both positive pieces to preserve descending zero-infimum nets. -/
theorem tendsto_positive_pieces_of_orderDecay {ι : Type*} [Preorder ι]
    (f : A →L[ℂ] ℂ) (p m : A →ₚ[ℂ] ℂ) (hsplit : ∀ x, f x = p x - m x)
    (hnear : HasSmallMassEffects p m)
    (hF : ∀ y : ι → A, Antitone y → (∀ i, y i ≤ 1) → IsGLB (Set.range y) 0 →
      Tendsto (fun i => f (y i)) atTop (𝓝 0))
    (x : ι → A) (hxanti : Antitone x) (hx1 : ∀ i, x i ≤ 1) (hx : IsGLB (Set.range x) 0) :
    Tendsto (fun i => p (x i)) atTop (𝓝 0) ∧ Tendsto (fun i => m (x i)) atTop (𝓝 0) := by
  have hp : Tendsto (fun i => p (x i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    let b (r : ℝ) := r + 2 * (Real.sqrt r * Real.sqrt ‖p 1‖)
    have hb0 : b 0 = 0 := by simp [b]
    have hbc : Continuous b := by fun_prop
    have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbb : Tendsto b (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [hb0] using hbc.tendsto (0 : ℝ)
      exact hbb.mono_left nhdsWithin_le_nhds
    have hbsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), b δ < ε / 2 :=
      hb.eventually (Iio_mem_nhds (half_pos hε))
    have hbpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδsmall⟩ := (hbpos.and hbsmall).exists
    obtain ⟨e, he0, he1, hec⟩ := hnear δ hδ
    have hpc : ‖p (1 - e)‖ ≤ δ := (le_add_of_nonneg_right (norm_nonneg _)).trans hec
    have hme : ‖m e‖ ≤ δ := (le_add_of_nonneg_left (norm_nonneg _)).trans hec
    obtain ⟨ha, h1, hz⟩ := Candidate2EffectOrder.descending_effects_conjugated x hxanti hx1 hx e he0 he1
    have hf := hF (fun i => e * x i * e) ha (fun i => (h1 i).2) hz
    have hfε : ∀ᶠ i in atTop, ‖f (e * x i * e)‖ < ε / 2 := by
      simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hf) (ε / 2) (half_pos hε)
    filter_upwards [hfε] with i hi
    rw [dist_zero_right]
    have hxi0 : 0 ≤ x i := hx.1 (Set.mem_range_self i)
    have hsq : 2 * (Real.sqrt ‖p (1 - e)‖ * Real.sqrt ‖p 1‖) ≤
        2 * (Real.sqrt δ * Real.sqrt ‖p 1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpc)
        (Real.sqrt_nonneg _)) (by norm_num)
    have hmain := norm_positive_le_compression f p m hsplit (x i) e hxi0 (hx1 i) he0 he1
    change δ + 2 * (Real.sqrt δ * Real.sqrt ‖p 1‖) < ε / 2 at hδsmall
    linarith
  refine ⟨hp, ?_⟩
  have hf := hF x hxanti hx1 hx
  have hmf : (fun i => m (x i)) = (fun i => p (x i) - f (x i)) := by
    funext i
    rw [hsplit, sub_sub_cancel]
  rw [hmf]
  simpa only [sub_zero] using hp.sub hf

end ExpectationGap.NormalJordanOrderBridge
