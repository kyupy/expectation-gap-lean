import ProjectionDomination
import ConcreteCornerAlgebra
import ConcreteNormalJordan
import DecreasingEffectsConverge

/-! A comparison known only on projections below a single cut controls
the compression of every positive element, by passing to the genuine corner.
Hence compressions at a dominated cut have normal order decay. -/

noncomputable section
open Set Filter Topology
open scoped ComplexOrder Classical
namespace ExpectationGap.LocalProjectionDominationDecay
open ConcreteVectorState Candidate2AlgebraCorner
open Candidate2ConcreteNormalJordan DecreasingEffects
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 65000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem le_on_compression (M : VonNeumannAlgebra H)
    (f φ : M.toStarSubalgebra →P[ℂ] ℂ) (r : M.toStarSubalgebra) (hr : IsStarProjection r) (C : ℝ)
    (hdom : ∀ p : M.toStarSubalgebra, IsStarProjection p → p ≤ r → (f p).re ≤ C*(φ p).re)
    (a : M.toStarSubalgebra) (ha : 0 ≤ a) :
    (f (r*a*r)).re ≤ C*(φ (r*a*r)).re := by
  let E := embedding M r hr
  have hproj (p : (corner M r hr).toStarSubalgebra) (hp : IsStarProjection p) :
      (f (E p)).re ≤ C*(φ (E p)).re := by
    apply hdom _ (hp.map E)
    have h := OrderHomClass.mono E (sub_nonneg.mp hp.one_sub.nonneg)
    simpa only [E,embedding_unit] using h
  have hc : 0 ≤ compression M r hr a := by
    apply (NonUnitalStarAlgHom.map_le_map_iff E (embedding_injective M r hr)).mp
    rw [map_zero,show E (compression M r hr a)=r*a*r from embedding_compression M r hr a]
    simpa only [hr.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg ha r
  let EL : (corner M r hr).toStarSubalgebra →L[ℂ] M.toStarSubalgebra :=
    (LinearMap.ofClass E).mkContinuous 1 (fun x => by
      change ‖embedding M r hr x‖ ≤ 1*‖x‖
      rw [norm_embedding,one_mul])
  have h := ProjectionDomination.dominates_positive (corner M r hr)
    (f.toContinuousLinearMap.comp EL) (φ.toContinuousLinearMap.comp EL) C hproj _ hc
  change (f (embedding M r hr (compression M r hr a))).re ≤ C*(φ (embedding M r hr (compression M r hr a))).re at h
  simpa only [embedding_compression] using h

theorem tendsto_compression {ι : Type*} [Preorder ι]
    (M : VonNeumannAlgebra H) (f φ : M.toStarSubalgebra →P[ℂ] ℂ) (hφ : IsUltraweak M φ)
    (r : M.toStarSubalgebra) (hr : IsStarProjection r) (C : ℝ)
    (hdom : ∀ p : M.toStarSubalgebra, IsStarProjection p → p ≤ r → (f p).re ≤ C*(φ p).re)
    (a : ι → M.toStarSubalgebra) (ha : Antitone a) (ha1 : ∀ i, a i ≤ 1)
    (hlb : IsGLB (range a) 0) :
    Tendsto (fun i => f (r*a i*r)) atTop (𝓝 0) := by
  have hlim := tendsto_ultraweak_zero_atTop M a ha ha1 hlb
  have hc := isUltraweak_compress M hφ r
  have hh := (@Continuous.tendsto _ _ (ultraweakTopology M) _ _ hc (normToWOT M 0)).comp hlim
  change Tendsto (fun i => φ (r*a i*r)) atTop (𝓝 (φ (r*0*r))) at hh
  simp only [mul_zero,zero_mul,map_zero] at hh
  have hpos (i : ι) : 0 ≤ r*a i*r := by
    simpa only [hr.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg (hlb.1 (mem_range_self i)) r
  have hrn (ψ : M.toStarSubalgebra →P[ℂ] ℂ) (i : ι) :
      ‖ψ (r*a i*r)‖=(ψ (r*a i*r)).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.norm_of_nonneg' (ψ.map_nonneg (hpos i)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hC : Tendsto (fun i => C*‖φ (r*a i*r)‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hh.norm.const_mul C
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by
    rw [hrn,hrn]
    exact le_on_compression M f φ r hr C hdom _ (hlb.1 (mem_range_self i))) hC

end ExpectationGap.LocalProjectionDominationDecay
#print axioms ExpectationGap.LocalProjectionDominationDecay.tendsto_compression
