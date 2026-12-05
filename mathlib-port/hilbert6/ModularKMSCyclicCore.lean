import ModularGaussianPVM
import GaussianSpectralFubini
import ModularGaussianKernels
import ModularCyclicShift
import Hilbert6.Operators.Modular.TakesakiKMS

/-! Actual cyclic KMS graph core for the modular operator of a standard pair. -/
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace
open Hilbert6.Modular Hilbert6.Spectral Hilbert6.Spectral.Unbounded
namespace ExpectationGap.ModularKMSCyclicCore
open ModularGaussianPVM ModularGaussianKernels GaussianSpectralFubini WeakOperatorSmearing
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem lift_fourier_multiplier {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (J x) = x) (k : ℝ → ℂ) (hk : Integrable k) (hkm : Measurable k)
    (g : ℝ → ℂ) (hg : g ∈ BddMeasurable ℝ)
    (hFourier : ∀ r : ℝ, 0 < r → ∫ s : ℝ, k s * character s (Real.log r) = g r)
    {p : H →L[ℂ] H} (hp : p ∈ M) :
    ∃ b ∈ M, b Ω = (spectralMeasure (modularOperator_isSelfAdjoint hM hΩ J hJ)).integral g (p Ω) := by
  let μ := spectralMeasure (modularOperator_isSelfAdjoint hM hΩ J hJ)
  let U := modularUnitaryGroup hM hΩ J hJ
  let V (s : ℝ) := (U s).toLinearIsometry.toContinuousLinearMap
  let A (s : ℝ) := V s ∘L p ∘L V (-s)
  let e (s r : ℝ) := character s (Real.log r)
  have hS := (modularUnitaryGroup_properties hM hΩ J hJ).2.1
  have hUS (x : H) : AEStronglyMeasurable (fun t => V t x) volume := (hS x).aestronglyMeasurable
  have hV (s : ℝ) : ‖V s‖ ≤ 1 := (U s).toLinearIsometry.norm_toContinuousLinearMap_le
  have hJoint : Continuous (fun z : ℝ × H => U z.1 z.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun s => (U s).isometry.lipschitzWith) hS
  have hA (x : H) : AEStronglyMeasurable (fun t => A t x) volume :=
    (hJoint.comp (continuous_id.prodMk (p.continuous.comp ((hS x).comp continuous_neg)))).aestronglyMeasurable
  have hnA (s : ℝ) : ‖A s‖ ≤ ‖p‖ := by
    apply (A s).opNorm_le_bound (norm_nonneg p)
    intro x
    change ‖U s (p (U (-s) x))‖ ≤ _
    rw [(U s).norm_map]
    simpa using p.le_opNorm (U (-s) x)
  have hChar (s r : ℝ) : e s r = Complex.exp (Complex.I * (s : ℂ) * (Real.log r : ℂ)) := by
    unfold e character; congr 1; ring
  have hu (s : ℝ) : V s = μ.integral (e s) := by
    rw [funext (hChar s)]
    exact (modularUnitaryGroup_eq_functionalCalculus hM hΩ J hJ s).2.2.2.1
  have he1 (s r : ℝ) : ‖e s r‖ ≤ 1 := by
    rw [hChar]; exact ((modularUnitaryGroup_eq_functionalCalculus hM hΩ J hJ s).2.1 r).le
  have hes (s : ℝ) : e s ∈ BddMeasurable ℝ := by
    refine ⟨?_, 1, he1 s⟩
    simp_rw [funext (hChar s)]
    exact (modularUnitaryGroup_eq_functionalCalculus hM hΩ J hJ s).1
  have hem : Measurable (Function.uncurry e) := by
    change Measurable (fun z : ℝ × ℝ => Complex.exp (Complex.I * (Real.log z.2 : ℂ) * (z.1 : ℂ)))
    fun_prop
  have hEq := smear_eq_spectral_integral μ k hk hkm e hem he1 hes V hu hUS hV g hg
    (fun x => (assoc_positive_ae μ (modularOperator_spectralMeasure_Iic_zero hM hΩ J hJ) x).mono
      (fun r hr => hFourier r hr))
  refine ⟨smear k hk A hA hnA, ?_, ?_⟩
  · rw [← hM.2]
    exact smear_mem_bicommutant M k hk A hA hnA (fun s => (modularAutomorphism_wellDefined hM hΩ J hJ s).1 p hp)
  · rw [← hEq, smear_apply, smear_apply]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    change k s • U s (p (U (-s) Ω)) = k s • U s (p Ω)
    rw [show U (-s) Ω = Ω from modularUnitaryGroup_apply_self hM hΩ J hJ (-s)]

/-- The pair consists of bounded elements of M satisfying the scalar KMS boundary
identity for every test element of M. -/
def cyclicPairs (M : Set (H →L[ℂ] H)) (Ω : H) : Set (H × H) :=
  {v | ∃ b ∈ M, ∃ c ∈ M, v = (b Ω, c Ω) ∧
    ∀ z ∈ M, ⟪Ω, (b * z) Ω⟫_ℂ = ⟪Ω, (z * c) Ω⟫_ℂ}

theorem modular_graph_le_closure_cyclicPairs {M : Set (H →L[ℂ] H)} {Ω : H}
    (hM : IsVonNeumannSet M) (hΩ : IsCyclicSeparatingVector M Ω) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (J x) = x) :
    ((modularOperator M Ω J).graph : Set (H × H)) ⊆ closure (cyclicPairs M Ω) := by
  let hΔ := modularOperator_isSelfAdjoint hM hΩ J hJ
  let μ := spectralMeasure hΔ
  apply (gaussian_orbit_graphCore _ hΔ (modularOperator_spectralMeasure_Iic_zero hM hΩ J hJ)
    ((fun p : H →L[ℂ] H => p Ω) '' M) hΩ.1).trans
  apply closure_mono
  rintro _ ⟨⟨⟨t, ht⟩, ⟨_, p, hp, rfl⟩⟩, rfl⟩
  let a : ℝ := (4*t)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have he : (4*a)⁻¹ = t := by dsimp [a]; field_simp
  have hm (q : ℝ) : Measurable (timeKernel a q) := by unfold timeKernel; fun_prop
  obtain ⟨b,hb,heb⟩ := lift_fourier_multiplier hM hΩ J hJ _ (timeKernel_integrable ha 0) (hm 0)
    (cutoff t) (cutoff_mem ht.le) (fun r hr => by simpa only [he, cutoff] using source_kernel_formula ha hr) hp
  obtain ⟨c,hc,hec⟩ := lift_fourier_multiplier hM hΩ J hJ _ (timeKernel_integrable ha 1) (hm 1)
    (coord * cutoff t) (coord_mul_cutoff_mem ht)
    (fun r hr => by simpa only [he, cutoff, coord, Pi.mul_apply] using image_kernel_formula ha hr) hp
  refine ⟨b,hb,c,hc,Prod.ext heb.symm hec.symm,?_⟩
  apply ModularCyclicShift.scalar_shift_of_modular_graph hM hΩ J hJ hb
  rw [heb, hec]
  have hg := smoothed_mem_graph μ ht (p Ω)
  have hG : pmapIntegral μ coord = modularOperator M Ω J := pmapIntegral_spectralMeasure hΔ
  rw [hG] at hg
  exact hg
end
end ExpectationGap.ModularKMSCyclicCore
