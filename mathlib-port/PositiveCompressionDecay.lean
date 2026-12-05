import NormalJordanOrderBridge
import Mathlib.Tactic.NoncommRing

/-! Local normal behavior of positive quadratic compressions propagates
to finite sums of compressors and to a mass-exhausting approximation. -/
noncomputable section
open Filter Set
open scoped Topology ComplexOrder

namespace ExpectationGap.PositiveCompressionDecay

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} {l : Filter ι}

theorem conjugate_add_le (x a b : A) (hx : 0 ≤ x) :
    star (a+b) * x * (a+b) ≤
      (star a * x * a + star b * x * b) + (star a * x * a + star b * x * b) := by
  apply sub_nonneg.mp
  have he : (star a * x * a + star b * x * b) + (star a * x * a + star b * x * b)
      - star (a+b) * x * (a+b) = star (a-b) * x * (a-b) := by
    simp only [star_add,star_sub]
    noncomm_ring
  rw [he]
  simpa only [star_star] using star_right_conjugate_nonneg hx (star (a-b))

theorem tendsto_conjugate_add (f : A →ₚ[ℂ] ℂ) (x : ι → A) (hx : ∀ i, 0 ≤ x i)
    (a b : A)
    (ha : Tendsto (fun i => f (star a * x i * a)) l (𝓝 0))
    (hb : Tendsto (fun i => f (star b * x i * b)) l (𝓝 0)) :
    Tendsto (fun i => f (star (a+b) * x i * (a+b))) l (𝓝 0) := by
  have hab (i : ι) :
      ‖f (star (a+b) * x i * (a+b))‖ ≤
        (‖f (star a * x i * a)‖ + ‖f (star b * x i * b)‖) +
        (‖f (star a * x i * a)‖ + ‖f (star b * x i * b)‖) := by
    have h := f.monotone' (conjugate_add_le (x i) a b (hx i))
    have h' := CStarAlgebra.norm_le_norm_of_le_of_nonneg h
      (f.map_nonneg (show 0 ≤ star (a+b) * x i * (a+b) by
        simpa only [star_star] using star_right_conjugate_nonneg (hx i) (star (a+b))))
    have hsum := norm_add_le (f (star a * x i * a)) (f (star b * x i * b))
    have h'' : ‖f (star (a+b) * x i * (a+b))‖ ≤
        ‖f ((star a * x i * a + star b * x i * b) +
          (star a * x i * a + star b * x i * b))‖ := h'
    simp only [map_add] at h''
    exact h''.trans ((norm_add_le _ _).trans (add_le_add hsum hsum))
  have hlim := (ha.norm.add hb.norm).add (ha.norm.add hb.norm)
  simp only [norm_zero,add_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun i => norm_nonneg _) hab

theorem tendsto_conjugate_finset (f : A →ₚ[ℂ] ℂ) (x : ι → A) (hx : ∀ i, 0 ≤ x i)
    {J : Type*} (s : Finset J) (e : J → A)
    (he : ∀ j ∈ s, Tendsto (fun i => f (star (e j) * x i * e j)) l (𝓝 0)) :
    Tendsto (fun i => f (star (∑ j ∈ s, e j) * x i * (∑ j ∈ s, e j))) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact tendsto_conjugate_add f x hx _ _ (he j (Finset.mem_insert_self _ _))
        (ih (fun k hk => he k (Finset.mem_insert_of_mem hk)))

theorem tendsto_of_approximating_compressions (f : A →ₚ[ℂ] ℂ)
    (x : ι → A) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (h : ∀ ε > 0, ∃ e : A, 0 ≤ e ∧ e ≤ 1 ∧
      2 * (Real.sqrt ‖f (1-e)‖ * Real.sqrt ‖f 1‖) < ε ∧
      Tendsto (fun i => f (e * x i * e)) l (𝓝 0)) :
    Tendsto (fun i => f (x i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨e,he0,he1,he,heLim⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp heLim (ε / 2) (half_pos hε)] with i hi
  simp only [dist_zero_right] at hi ⊢
  calc
    ‖f (x i)‖ ≤ ‖f (x i) - f (e*x i*e)‖ + ‖f (e*x i*e)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f (x i) - f (e*x i*e)) (f (e*x i*e))
    _ < ε / 2 + ε / 2 := add_lt_add
      ((NormalJordanOrderBridge.norm_positive_sub_compress_le f _ _ (hx i) (hx1 i) he0 he1).trans_lt he) hi
    _ = ε := add_halves ε

end ExpectationGap.PositiveCompressionDecay
#print axioms ExpectationGap.PositiveCompressionDecay.tendsto_conjugate_finset
#print axioms ExpectationGap.PositiveCompressionDecay.tendsto_of_approximating_compressions
