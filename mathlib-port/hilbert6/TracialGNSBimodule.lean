import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Central correspondence vectors and tracial GNS compression

A central vector with the same scalar coefficients as the GNS vector
defines an isometry on completion. The isometry intertwines both
actions on the dense orbit; compression then belongs to the left
von Neumann algebra when the right action has the stated commutant range.
-/

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace Candidate2TracialGNS

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Left orbit of the represented algebra at the chosen vector. -/
private def orbit (M : VonNeumannAlgebra H) (Ω : H) : M.toStarSubalgebra →ₗ[ℂ] H :=
  (ContinuousLinearMap.apply ℂ H Ω).toLinearMap.comp M.toStarSubalgebra.subtype.toLinearMap

private def reprOrbit (M : VonNeumannAlgebra H)
    (L : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K) :
    M.toStarSubalgebra →ₗ[ℂ] K :=
  (ContinuousLinearMap.apply ℂ K ξ).toLinearMap.comp L.toLinearMap

/-- Matching scalar vector coefficients gives matching norms of the dense orbit vectors. -/
theorem norm_orbit_eq (M : VonNeumannAlgebra H) (Ω : H)
    (L : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K)
    (hstate : ∀ a : M.toStarSubalgebra, ⟪ξ, L a ξ⟫_ℂ = ⟪Ω, a.val Ω⟫_ℂ)
    (a : M.toStarSubalgebra) : ‖L a ξ‖ = ‖a.val Ω‖ := by
  have he := hstate (star a * a)
  rw [map_mul, map_star] at he
  change ⟪ξ, (star (L a)) (L a ξ)⟫_ℂ = ⟪Ω, (star a.val) (a.val Ω)⟫_ℂ at he
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [norm_pow] using congrArg (fun z : ℂ => ‖z‖) he

/-- The map aΩ ↦ aξ extends to a Hilbert space isometry and intertwines
the left and right actions; normality and the absence of central vectors
are not assumptions for this construction. -/
theorem exists_central_vector_isometry (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω)
    (L : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K)
    (R₀ : M.toStarSubalgebra → (H →L[ℂ] H)) (R : M.toStarSubalgebra → (K →L[ℂ] K))
    (hstate : ∀ a : M.toStarSubalgebra, ⟪ξ, L a ξ⟫_ℂ = ⟪Ω, a.val Ω⟫_ℂ)
    (hcore : ∀ a b : M.toStarSubalgebra, R₀ a (b.val Ω) = (b*a).val Ω)
    (hLR : ∀ b a : M.toStarSubalgebra, Commute (L b) (R a))
    (hcentral : ∀ a : M.toStarSubalgebra, R a ξ = L a ξ) :
    ∃ V : H →ₗᵢ[ℂ] K, V Ω = ξ ∧
      (∀ a, V (a.val Ω) = L a ξ) ∧
      (∀ a, V.toContinuousLinearMap.comp a.val = (L a).comp V.toContinuousLinearMap) ∧
      ∀ a, V.toContinuousLinearMap.comp (R₀ a) = (R a).comp V.toContinuousLinearMap := by
  let e := orbit M Ω
  have hd : DenseRange e := hcyc
  let f := reprOrbit M L ξ
  have hn (a : M.toStarSubalgebra) : ‖f a‖ = ‖e a‖ := norm_orbit_eq M Ω L ξ hstate a
  let V := f.extendOfIsometry hd hn
  have hV (a : M.toStarSubalgebra) : V (a.val Ω) = L a ξ :=
    LinearMap.extendOfIsometry_eq f hd hn a
  have hVΩ := hV 1
  change V ((1 : H →L[ℂ] H) Ω) = L 1 ξ at hVΩ
  rw [map_one, one_apply_eq_self, one_apply_eq_self] at hVΩ
  refine ⟨V, hVΩ, hV, ?_, ?_⟩
  · intro a
    apply ContinuousLinearMap.ext
    have he : (fun x : H => V (a.val x)) = fun x => L a (V x) := by
      apply hcyc.equalizer (V.continuous.comp a.val.continuous) ((L a).continuous.comp V.continuous)
      funext b
      change V ((a*b).val Ω) = L a (V (b.val Ω))
      rw [hV (a*b), hV b, map_mul]
      rfl
    exact congrFun he
  · intro a
    apply ContinuousLinearMap.ext
    have he : (fun x : H => V (R₀ a x)) = fun x => R a (V x) := by
      apply hcyc.equalizer (V.continuous.comp (R₀ a).continuous) ((R a).continuous.comp V.continuous)
      funext b
      change V (R₀ a (b.val Ω)) = R a (V (b.val Ω))
      rw [hcore a b, hV (b*a), hV b, map_mul]
      change L b (L a ξ) = R a (L b ξ)
      rw [← hcentral a]
      exact congrArg (fun T : K →L[ℂ] K => T ξ) (hLR b a).eq
    exact congrFun he

/-- Compressing an operator commuting with the ambient right action gives an
operator in the concrete left algebra, provided the standard right action
generates its commutant. Both star identities are used to pass to the adjoint. -/
theorem compress_mem_left (M : VonNeumannAlgebra H)
    (V : H →L[ℂ] K) (U : K →L[ℂ] K)
    (R₀ : M.toStarSubalgebra → (H →L[ℂ] H)) (R : M.toStarSubalgebra → (K →L[ℂ] K))
    (hRange : Set.range R₀ = Set.centralizer (M : Set (H →L[ℂ] H)))
    (hR₀ : ∀ a, R₀ (star a) = (R₀ a).adjoint)
    (hR : ∀ a, R (star a) = (R a).adjoint)
    (hV : ∀ a, V.comp (R₀ a) = (R a).comp V)
    (hU : ∀ a, Commute U (R a)) :
    V.adjoint.comp (U.comp V) ∈ M := by
  change V.adjoint.comp (U.comp V) ∈ (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer, ← hRange]
  rintro _ ⟨a, rfl⟩
  have hs := congrArg ContinuousLinearMap.adjoint (hV (star a))
  simp only [hR₀, hR, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at hs
  have hin x : V (R₀ a x) = R a (V x) :=
    congrArg (fun T : H →L[ℂ] K => T x) (hV a)
  have hout x : R₀ a (V.adjoint x) = V.adjoint (R a x) :=
    congrArg (fun T : K →L[ℂ] H => T x) hs
  have hcomm x : U (R a x) = R a (U x) :=
    congrArg (fun T : K →L[ℂ] K => T x) (hU a).eq
  apply ContinuousLinearMap.ext
  intro x
  change R₀ a (V.adjoint (U (V x))) = V.adjoint (U (V (R₀ a x)))
  rw [hout, hin, hcomm]

end Candidate2TracialGNS

#print axioms Candidate2TracialGNS.norm_orbit_eq
#print axioms Candidate2TracialGNS.exists_central_vector_isometry
#print axioms Candidate2TracialGNS.compress_mem_left

namespace Candidate2TracialGNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace identity tested on the represented algebra. -/
def IsTracialVector (M : VonNeumannAlgebra H) (Ω : H) : Prop :=
  ∀ a b : M.toStarSubalgebra, ⟪Ω, (a*b).val Ω⟫_ℂ = ⟪Ω, (b*a).val Ω⟫_ℂ

theorem norm_star_orbit (M : VonNeumannAlgebra H) (Ω : H)
    (hτ : IsTracialVector M Ω) (a : M.toStarSubalgebra) :
    ‖(star a).val Ω‖ = ‖a.val Ω‖ := by
  have h := hτ a (star a)
  change ⟪Ω, a.val ((star a.val) Ω)⟫_ℂ = ⟪Ω, (star a.val) (a.val Ω)⟫_ℂ at h
  simp only [ContinuousLinearMap.star_eq_adjoint] at h
  have he := ContinuousLinearMap.adjoint_inner_right a.val.adjoint Ω (a.val.adjoint Ω)
  rw [ContinuousLinearMap.adjoint_adjoint] at he
  rw [he, ContinuousLinearMap.adjoint_inner_right a.val Ω (a.val Ω), inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [norm_pow, ContinuousLinearMap.star_eq_adjoint] using congrArg (fun z : ℂ => ‖z‖) h

/-- Extend the star operation on the tracial orbit to an antiunitary. -/
def traceConjugation (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω) (hτ : IsTracialVector M Ω) :
    H ≃ₗᵢ⋆[ℂ] H :=
  (starLinearEquiv ℂ : M.toStarSubalgebra ≃ₗ⋆[ℂ] M.toStarSubalgebra).extendOfIsometry
    (orbit M Ω) (orbit M Ω) hcyc hcyc (norm_star_orbit M Ω hτ)

theorem traceConjugation_core (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω) (hτ : IsTracialVector M Ω)
    (a : M.toStarSubalgebra) :
    traceConjugation M Ω hcyc hτ (a.val Ω) = (star a).val Ω :=
  LinearEquiv.extendOfIsometry_eq _ _ _ hcyc hcyc (norm_star_orbit M Ω hτ) a

theorem traceConjugation_inv (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω) (hτ : IsTracialVector M Ω)
    (x : H) :
    traceConjugation M Ω hcyc hτ (traceConjugation M Ω hcyc hτ x) = x := by
  let W := traceConjugation M Ω hcyc hτ
  apply congrFun (hcyc.equalizer (W.continuous.comp W.continuous) continuous_id ?_) x
  funext a
  change W (W (a.val Ω)) = a.val Ω
  rw [traceConjugation_core, traceConjugation_core, star_star]

omit [CompleteSpace H] in
/-- An antiunitary conjugates the scalar inner product. Prove real parts
from norm squares and imaginary parts by multiplication by i. -/
theorem antiunitary_inner (W : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪W x, W y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  have re_eq (x y : H) : (⟪W x, W y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
    have h₁ := norm_add_sq (𝕜 := ℂ) (W x) (W y)
    have h₂ := norm_add_sq (𝕜 := ℂ) x y
    rw [← W.map_add] at h₁
    simp only [LinearIsometryEquiv.norm_map] at h₁
    change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪W x,W y⟫_ℂ).re + ‖y‖^2 at h₁
    change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at h₂
    linarith only [h₁,h₂]
  apply Complex.ext
  · simpa only [Complex.star_def, Complex.conj_re] using re_eq x y
  · have hi := re_eq x (Complex.I • y)
    rw [W.map_smulₛₗ] at hi
    change (⟪W x, (star Complex.I) • W y⟫_ℂ).re = (⟪x, Complex.I • y⟫_ℂ).re at hi
    simp only [Complex.star_def, Complex.conj_I, inner_smul_right, Complex.mul_re,
      Complex.neg_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, neg_mul,
      zero_sub, neg_neg] at hi
    simpa only [Complex.star_def, Complex.conj_im] using hi

/-- The bounded linear operator given by two conjugate-linear copies of W
and one adjoint. Its orbit action is right multiplication. -/
def tracialRight (W : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) :
    H →L[ℂ] H :=
  (((W.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).comp (star a.val)).comp
      (W.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H))

theorem tracialRight_core (W : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H) (Ω : H)
    (hW : ∀ a : M.toStarSubalgebra, W (a.val Ω) = (star a).val Ω)
    (a b : M.toStarSubalgebra) : tracialRight W M a (b.val Ω) = (b*a).val Ω := by
  change W ((star a.val) (W (b.val Ω))) = _
  rw [hW b]
  change W (((star a)*(star b)).val Ω) = _
  rw [hW _, star_mul, star_star, star_star]

theorem range_tracialRight_subset_commutant
    (W : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω)
    (hW : ∀ a : M.toStarSubalgebra, W (a.val Ω) = (star a).val Ω) :
    Set.range (tracialRight W M) ⊆ Set.centralizer (M : Set (H →L[ℂ] H)) := by
  rintro _ ⟨a, rfl⟩ b hb
  let c : M.toStarSubalgebra := ⟨b,hb⟩
  apply ContinuousLinearMap.ext
  have he : (fun x : H => b (tracialRight W M a x)) = fun x => tracialRight W M a (b x) := by
    apply hcyc.equalizer (b.continuous.comp (tracialRight W M a).continuous)
      ((tracialRight W M a).continuous.comp b.continuous)
    funext d
    change c.val (tracialRight W M a (d.val Ω)) = tracialRight W M a ((c*d).val Ω)
    rw [tracialRight_core W M Ω hW, tracialRight_core W M Ω hW]
    change (c * (d*a)).val Ω = ((c*d)*a).val Ω
    rw [mul_assoc]
  exact congrFun he

/-- If W conjugates the dense left orbit by star, the same formula holds on
the orbit of the commutant. This is the key tracial duality argument. -/
theorem conjugation_commutant_core
    (W : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω)
    (hinv : ∀ x, W (W x) = x)
    (hW : ∀ a : M.toStarSubalgebra, W (a.val Ω) = (star a).val Ω)
    (T : M.commutant.toStarSubalgebra) :
    W (T.val Ω) = (star T).val Ω := by
  apply ext_inner_left ℂ
  have he : (fun x : H => ⟪x,W (T.val Ω)⟫_ℂ) =
      (fun x : H => ⟪x,(star T).val Ω⟫_ℂ) := by
    apply hcyc.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext a
    change ⟪a.val Ω, W (T.val Ω)⟫_ℂ = ⟪a.val Ω, (star T).val Ω⟫_ℂ
    have hi := antiunitary_inner W (W (a.val Ω)) (T.val Ω)
    rw [hinv, hW] at hi
    rw [hi, show (star ⟪(star a).val Ω, T.val Ω⟫_ℂ) = ⟪T.val Ω, (star a).val Ω⟫_ℂ
      from inner_conj_symm _ _]
    change ⟪T.val Ω, (star a.val) Ω⟫_ℂ = ⟪a.val Ω, (star T.val) Ω⟫_ℂ
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun x => ⟪x,Ω⟫_ℂ)
      (congrArg (fun A : H →L[ℂ] H => A Ω) ((M.mem_commutant_iff.mp T.property) a.val a.property))
  exact congrFun he

/-- The concrete tracial right action fills the entire left commutant.
There is no assumption about absence of central correspondence vectors
and no use of the modular theorem in this tracial argument. -/
theorem range_tracialRight_eq_commutant
    (W : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω)
    (hcycR : DenseRange fun b : M.commutant.toStarSubalgebra => b.val Ω)
    (hinv : ∀ x, W (W x) = x)
    (hW : ∀ a : M.toStarSubalgebra, W (a.val Ω) = (star a).val Ω) :
    Set.range (tracialRight W M) = Set.centralizer (M : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (range_tracialRight_subset_commutant W M Ω hcyc hW) ?_
  intro T hT
  let t : M.commutant.toStarSubalgebra := ⟨T, by
    change T ∈ (M.commutant : Set (H →L[ℂ] H))
    rwa [M.coe_commutant]⟩
  let P := tracialRight W M.commutant (star t)
  have hP := range_tracialRight_subset_commutant W M.commutant Ω hcycR
    (conjugation_commutant_core W M Ω hcyc hinv hW) (Set.mem_range_self (star t))
  have hp : P ∈ M := by
    change P ∈ (M : Set (H →L[ℂ] H))
    rw [← M.centralizer_centralizer, ← M.coe_commutant]
    exact hP
  refine ⟨star ⟨P,hp⟩,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change W ((star (star P)) (W x)) = T x
  rw [star_star]
  change W (W ((star (star T)) (W (W x)))) = T x
  rw [star_star, hinv, hinv]

end Candidate2TracialGNS

#print axioms Candidate2TracialGNS.traceConjugation_core
#print axioms Candidate2TracialGNS.traceConjugation_inv
#print axioms Candidate2TracialGNS.conjugation_commutant_core
#print axioms Candidate2TracialGNS.range_tracialRight_eq_commutant

namespace Candidate2TracialGNS

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The bounded right action respects the adjoint. -/
theorem tracialRight_adjoint (W : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H)
    (hinv : ∀ x, W (W x) = x) (a : M.toStarSubalgebra) :
    tracialRight W M (star a) = (tracialRight W M a).adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪y, W ((star (star a.val)) (W x))⟫_ℂ = ⟪W ((star a.val) (W y)), x⟫_ℂ
  rw [star_star]
  have h₁ := antiunitary_inner W (W y) (a.val (W x))
  have h₂ := antiunitary_inner W ((star a.val) (W y)) (W x)
  rw [hinv] at h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- On a tracial standard pair the central-vector isometry gives a
compression into the left von Neumann algebra and fixes its represented
left action. The ambient right action is required to commute with the
ambient left action, agree on the central vector, and respect adjoints.
The existence and central support of that vector are separate inputs. -/
theorem exists_tracial_compression (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange fun a : M.toStarSubalgebra => a.val Ω)
    (hcycR : DenseRange fun b : M.commutant.toStarSubalgebra => b.val Ω)
    (hτ : IsTracialVector M Ω)
    (L : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K)
    (R : M.toStarSubalgebra → (K →L[ℂ] K))
    (hstate : ∀ a : M.toStarSubalgebra, ⟪ξ,L a ξ⟫_ℂ = ⟪Ω,a.val Ω⟫_ℂ)
    (hLR : ∀ b a : M.toStarSubalgebra, Commute (L b) (R a))
    (hcentral : ∀ a : M.toStarSubalgebra, R a ξ = L a ξ)
    (hR : ∀ a, R (star a) = (R a).adjoint) :
    ∃ V : H →ₗᵢ[ℂ] K, V Ω = ξ ∧
      (∀ a : M.toStarSubalgebra,
        V.toContinuousLinearMap.adjoint.comp ((L a).comp V.toContinuousLinearMap) = a.val) ∧
      ∀ U : K →L[ℂ] K, (∀ a, Commute U (R a)) →
        V.toContinuousLinearMap.adjoint.comp (U.comp V.toContinuousLinearMap) ∈ M := by
  let W := traceConjugation M Ω hcyc hτ
  have hW := traceConjugation_core M Ω hcyc hτ
  have hWinv := traceConjugation_inv M Ω hcyc hτ
  let R₀ := tracialRight W M
  have hR₀ := tracialRight_adjoint W M hWinv
  have hRange := range_tracialRight_eq_commutant W M Ω hcyc hcycR hWinv hW
  obtain ⟨V, hV, _, hl, hr⟩ := exists_central_vector_isometry M Ω hcyc L ξ R₀ R
    hstate (tracialRight_core W M Ω hW) hLR hcentral
  refine ⟨V,hV,?_,fun U hU => compress_mem_left M _ U R₀ R hRange hR₀ hR hr hU⟩
  intro a
  rw [← hl a]
  change (V.toContinuousLinearMap.adjoint.comp V.toContinuousLinearMap).comp a.val = a.val
  rw [V.adjoint_comp_self]
  rfl

end Candidate2TracialGNS

#print axioms Candidate2TracialGNS.tracialRight_adjoint
#print axioms Candidate2TracialGNS.exists_tracial_compression
