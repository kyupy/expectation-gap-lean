import FaithfulPolarSign
import RelativeSignCommutation

/-! Ambient support commutation before passing to the faithful corner.
Density of the shifted (second) coordinates in the KMS graph core and a
bounded GNS comparison replace ultraweak approximation of algebra elements. -/
open Set ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexOrder
open Hilbert6.Modular Hilbert6.Spectral.Unbounded
namespace ExpectationGap.RelativePolarSupport
open StateCentralizerDominance RelativeSignCommutation FaithfulPolarSign
open Candidate2DominatedGNS Candidate2MathlibGNS
noncomputable section
variable {A P : Type*} [CStarAlgebra P] [CStarAlgebra A]
  [PartialOrder P] [StarOrderedRing P] [PartialOrder A] [StarOrderedRing A]

private theorem orbit_zero_iff (ρ : A →ₚ[ℂ] ℂ) (x : A) :
    orbit ρ x=0 ↔ ρ (star x*x)=0 := by
  rw [vector_value, map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,gns_apply_cyclicVector,inner_self_eq_zero]
private theorem orbit_mul (ρ : A →ₚ[ℂ] ℂ) (x y : A) :
    ρ.gnsStarAlgHom x (orbit ρ y)=orbit ρ (x*y) := by
  unfold orbit
  rw [← gns_apply_cyclicVector ρ y, ← gns_apply_cyclicVector ρ (x*y),map_mul]
  rfl

theorem support_commutes (φ : P →P[ℂ] ℂ) (hf : ∀ x, 0 ≤ x → φ x=0 → x=0)
    (hP : IsVonNeumannSet (Set.range φ.toPositiveLinearMap.gnsStarAlgHom))
    (hΩ : IsCyclicSeparatingVector (Set.range φ.toPositiveLinearMap.gnsStarAlgHom)
      (cyclicVector φ.toPositiveLinearMap))
    (ρ : A →ₚ[ℂ] ℂ) (e s : A) (he : IsStarProjection e) (hs : IsSelfAdjoint s)
    (hse : e*s=s) (hs2 : s*s=e) (hNull : ρ (1-e)=0)
    (hSupp : ∀ x, ρ (star x*x)=0 ↔ x*e=0) (hFaith : FaithfulOnCorner ρ e)
    (j : P →⋆ₐ[ℂ] A) (S : A →L[ℂ] P) (hStar : ∀ x, S (star x)=star (S x))
    (hL : ∀ p x, S (j p*x)=p*S x) (hR : ∀ x p, S (x*j p)=S x*p)
    (hPolar : ∀ x, φ (S x)=ρ (s*x)) : ∀ p, Commute e (j p) := by
  let θ := φ.toPositiveLinearMap
  have heL (x : A) : ρ (e*x)=ρ x := by
    have h := (ExpectationGapCompression.null_effect_mul ρ (sub_nonneg.mpr he.le_one)
      (sub_le_self 1 he.nonneg) hNull).1 x
    rw [sub_mul,one_mul,map_sub,sub_eq_zero] at h
    exact h.symm
  have hD (x : P) : ρ (j x)=φ (S s*x) := by
    rw [← hR, hPolar, ← mul_assoc, hs2, heL]
  have hS : IsSelfAdjoint (S s) := by change star (S s)=S s; rw [← hStar,hs.star_eq]
  have hp (x : P) (hx : 0 ≤ x) : 0 ≤ φ (S s*x) := hD x ▸ ρ.map_nonneg (map_nonneg j hx)
  have hdom (x : P) (hx : 0 ≤ x) : ρ (j x) ≤ (‖S s‖:ℂ)*θ x := by
    rw [hD]
    exact leftDensity_le_norm φ (nonneg_of_leftDensity φ hf hS hp) (mem_stateCentralizer_of_leftDensity φ _ hS hp) hx
  let W := comparison θ ρ j (norm_nonneg (S s)) hdom
  have hW (p : P) : W (orbit θ p)=orbit ρ (j p) := comparison_apply_cyclic θ ρ j _ hdom p
  let Z := (ρ.gnsStarAlgHom (1-e)).comp W
  have hZ (p : P) : Z (orbit θ p)=orbit ρ ((1-e)*j p) := by
    change ρ.gnsStarAlgHom (1-e) (W (orbit θ p)) = _
    rw [hW,orbit_mul]
  obtain ⟨_,basis,-⟩ := exists_hilbertBasis ℂ θ.GNS
  let C := referenceConjugation basis
  let Δ := modularOperator (Set.range θ.gnsStarAlgHom) (cyclicVector θ) C
  have hC := (referenceConjugation_properties basis).1
  have hG : (Δ.graph : Set _) = closure (pairs θ) := graph_eq θ hP hΩ C hC
  have hDense : DenseRange Δ := by
    obtain ⟨-,hsa,hd,hker,-⟩ := modularOperator_properties hP hΩ C hC
    change Dense (Hilbert6.Spectral.Unbounded.range Δ : Set θ.GNS)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      orthogonal_range_eq_ker_adjoint hd,LinearPMap.isSelfAdjoint_def.mp hsa,hker]
  let K : Set (θ.GNS × θ.GNS) := {v | Z v.2=0}
  have hClosed : IsClosed K := isClosed_eq (Z.continuous.comp continuous_snd) continuous_const
  have hpairs : pairs θ ⊆ K := by
    rintro _ ⟨b,c,rfl,hbc⟩
    have hstar : ShiftIdentity φ (star c) (star b) := by
      intro z
      have h := congrArg star (hbc (star z)).symm
      change θ (star c*z)=θ (z*star b)
      simpa only [← map_star θ,star_mul,star_star] using h
    have hz := support_off_diagonal_zero ρ (φ ∘ S) he.isSelfAdjoint hs hse hs2 hFaith hPolar
      (relative_shift_of_bimodule φ j S hL hR hstar)
    have hz' := congrArg star hz
    simp only [star_mul, star_sub,star_one,he.isSelfAdjoint.star_eq,← map_star j,star_star,
      star_zero,← mul_assoc] at hz'
    change Z (orbit θ c)=0
    rw [hZ,orbit_zero_iff]
    exact (hSupp _).2 hz'
  have hzero (x : Δ.domain) : Z (Δ x)=0 := by
    have hk : ((x:θ.GNS), Δ x) ∈ closure (pairs θ) := by rw [← hG]; exact Δ.mem_graph x
    exact closure_minimal hpairs hClosed hk
  have hZall : ∀ x, Z x=0 := congrFun (hDense.equalizer Z.continuous continuous_const (funext hzero))
  have hcross (p : P) : (1-e)*j p*e=0 := by
    apply (hSupp _).1
    rw [← orbit_zero_iff,← hZ,hZall]
  intro p
  have h' := congrArg star (hcross (star p))
  simp only [star_mul,star_sub,star_one,he.isSelfAdjoint.star_eq,← map_star j,star_star,star_zero] at h'
  have h1 := hcross p
  rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at h1
  rw [mul_sub,mul_one,mul_sub,sub_eq_zero] at h'
  exact h'.trans ((mul_assoc e (j p) e).symm.trans h1.symm)
end
end ExpectationGap.RelativePolarSupport
#print axioms ExpectationGap.RelativePolarSupport.support_commutes
