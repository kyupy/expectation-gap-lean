import DecreasingEffectsConverge
import HermitianSymmetrization
import ScalarJordanExistence
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Ring

/-!
# Isometric scalar extension on an enveloping representation

The two analytic inputs to the ordinary scalar extension are stated at the level
of a concrete representation: WOT density on the closed unit ball, and realization
of original states by unit vectors. Neither input presumes extension of arbitrary
bounded scalar functionals. Ordinary Jordan decomposition then gives the scalar
extensions, and bounded WOT-to-ultraweak convergence gives uniqueness and exact
operator norm. The universal GNS construction and Kaplansky density supplying
these two inputs are logically separate from this module.
-/

noncomputable section
open Filter Set
open scoped InnerProductSpace ComplexOrder Topology

namespace ExpectationGap.OrdinaryScalarExtension

open ConcreteVectorState DecreasingEffects
open Candidate2Hermitian Candidate2ScalarJordan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type*} [CStarAlgebra A]

attribute [local instance] cstarAlgebra

/-- The closed source unit ball represented with the inherited WOT. -/
def representedUnitBall (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) :
    Set (WOTCarrier M) :=
  range fun x : {a : A // ‖a‖ ≤ 1} => normToWOT M (π x.val)

/-- The precise bounded density input, using the actual WOT closure. -/
def WOTBallDense (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) : Prop :=
  ∀ Y : M.toStarSubalgebra, ‖Y‖ ≤ 1 → normToWOT M Y ∈ closure (representedUnitBall M π)

/-- A bounded scalar functional continuous in the named concrete ultraweak topology. -/
def NormalScalar (M : VonNeumannAlgebra H) (F : M.toStarSubalgebra →L[ℂ] ℂ) : Prop :=
  Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => F (wotToNorm M T))

/-- The extension relation is only pointwise on represented elements. -/
def ExtendsScalar (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra)
    (F : M.toStarSubalgebra →L[ℂ] ℂ) (f : A →L[ℂ] ℂ) : Prop :=
  ∀ a : A, F (π a) = f a

/-- A fixed closed scalar bound survives bounded WOT closure.
This does not replace the ultraweak topology by WOT on unbounded sets. -/
theorem norm_le_of_mem_bounded_wotClosure (M : VonNeumannAlgebra H)
    (F : M.toStarSubalgebra →L[ℂ] ℂ) (hF : NormalScalar M F)
    {S : Set (WOTCarrier M)} {T : WOTCarrier M} (hT : T ∈ closure S)
    {B c : ℝ} (hB : ∀ X ∈ S, ‖X.val.toCLM‖ ≤ B)
    (hc : ∀ X ∈ S, ‖F (wotToNorm M X)‖ ≤ c) : ‖F (wotToNorm M T)‖ ≤ c := by
  have : (𝓝[S] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hT
  have hinside : ∀ᶠ X : WOTCarrier M in 𝓝[S] T, X ∈ S := self_mem_nhdsWithin
  have hwot : Tendsto (id : WOTCarrier M → WOTCarrier M) (𝓝[S] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := tendsto_ultraweak_of_wot_of_bounded M hwot (hinside.mono hB)
  have hs := (@Continuous.tendsto _ _ (ultraweakTopology M) inferInstance _ hF T).comp hu
  exact le_of_tendsto hs.norm (hinside.mono hc)

private theorem normalScalar_zero (M : VonNeumannAlgebra H) :
    NormalScalar M (0 : M.toStarSubalgebra →L[ℂ] ℂ) := by
  change Continuous[ultraweakTopology M, inferInstance] (fun _ : WOTCarrier M => (0 : ℂ))
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  exact continuous_const

theorem NormalScalar.smul {M : VonNeumannAlgebra H} {F : M.toStarSubalgebra →L[ℂ] ℂ}
    (hF : NormalScalar M F) (c : ℂ) : NormalScalar M (c • F) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  have hc : Continuous (fun T : WOTCarrier M => F (wotToNorm M T)) := hF
  exact hc.const_smul c

theorem NormalScalar.add {M : VonNeumannAlgebra H} {F G : M.toStarSubalgebra →L[ℂ] ℂ}
    (hF : NormalScalar M F) (hG : NormalScalar M G) : NormalScalar M (F + G) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  have hc : Continuous (fun T : WOTCarrier M => F (wotToNorm M T)) := hF
  have hd : Continuous (fun T : WOTCarrier M => G (wotToNorm M T)) := hG
  exact hc.add hd

theorem NormalScalar.sub {M : VonNeumannAlgebra H} {F G : M.toStarSubalgebra →L[ℂ] ℂ}
    (hF : NormalScalar M F) (hG : NormalScalar M G) : NormalScalar M (F - G) := by
  let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
  have hc : Continuous (fun T : WOTCarrier M => F (wotToNorm M T)) := hF
  have hd : Continuous (fun T : WOTCarrier M => G (wotToNorm M T)) := hG
  exact hc.sub hd

/-- The norm of an existing normal extension is exactly the original norm.
The upper estimate only uses the closed unit ball, not global WOT continuity. -/
theorem norm_eq_of_normal_extension (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π) (hD : WOTBallDense M π)
    (f : A →L[ℂ] ℂ) (F : M.toStarSubalgebra →L[ℂ] ℂ) (hF : NormalScalar M F)
    (hExt : ExtendsScalar M π F f) : ‖F‖ = ‖f‖ := by
  have hn (x : A) : ‖π x‖ = ‖x‖ := NonUnitalStarAlgHom.norm_map π hπ x
  refine le_antisymm (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg f) ?_) ?_
  · intro Y hY
    refine norm_le_of_mem_bounded_wotClosure M F hF (hD Y hY.le) (B := 1) ?_ ?_
    · rintro X ⟨x, hx⟩
      rw [← hx]
      change ‖π x.val‖ ≤ 1
      rw [hn]
      exact x.property
    · rintro X ⟨x, hx⟩
      rw [← hx]
      change ‖F (π x.val)‖ ≤ ‖f‖
      rw [hExt x.val]
      exact (f.le_opNorm x.val).trans (mul_le_of_le_one_right (norm_nonneg f) x.property)
  · refine f.opNorm_le_bound (norm_nonneg F) fun x => ?_
    rw [← hExt x, ← hn x]
    exact F.le_opNorm _

/-- Bounded WOT density implies uniqueness of a normal scalar extension. -/
theorem normal_extension_unique (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π) (hD : WOTBallDense M π)
    (f : A →L[ℂ] ℂ) {F G : M.toStarSubalgebra →L[ℂ] ℂ}
    (hF : NormalScalar M F) (hG : NormalScalar M G)
    (hFext : ExtendsScalar M π F f) (hGext : ExtendsScalar M π G f) : F = G := by
  have hdiff : ExtendsScalar M π (F - G) 0 := by
    intro x
    simp only [sub_apply, hFext x, hGext x, sub_self, zero_apply]
  have he := norm_eq_of_normal_extension M π hπ hD 0 (F - G) (hF.sub hG) hdiff
  exact sub_eq_zero.mp (norm_eq_zero.mp (he.trans norm_zero))

section StateRealization

variable [PartialOrder A] [StarOrderedRing A]

/-- The universal-GNS input: each positive normalized source functional is the
restriction of a single unit-vector coefficient on the represented Hilbert space. -/
def RealizesStates (M : VonNeumannAlgebra H) (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) : Prop :=
  ∀ ω : A →P[ℂ] ℂ, ω 1 = 1 → ∃ ξ : H, ‖ξ‖ = 1 ∧
    ∀ x : A, vectorFunctional M ξ (π x) = ω x

/-- A positive functional extends as zero or a single scalar multiple of an
actual vector functional supplied by the state-realization premise. -/
theorem exists_normal_extension_positive (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : RealizesStates M π) (p : A →P[ℂ] ℂ) :
    ∃ F : M.toStarSubalgebra →L[ℂ] ℂ, NormalScalar M F ∧
      ExtendsScalar M π F (p : A →L[ℂ] ℂ) := by
  let pL : A →L[ℂ] ℂ := p
  by_cases hp : ‖pL‖ = 0
  · have hpL : pL = 0 := norm_eq_zero.mp hp
    exact ⟨0, normalScalar_zero M, fun x => by change (0 : ℂ) = pL x; simp only [hpL, zero_apply]⟩
  let c := p 1
  have hnorm := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one p
  have hc : (‖pL‖ : ℂ) = c := hnorm
  have hcN : ‖c‖ = ‖pL‖ := by
    rw [← hc, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hcN.trans_ne hp)
  let ωL : A →L[ℂ] ℂ := c⁻¹ • pL
  have hωN : ‖ωL‖ = 1 := by
    change ‖c⁻¹ • pL‖ = 1
    rw [norm_smul, norm_inv, hcN, inv_mul_cancel₀ hp]
  have hω1 : ωL 1 = 1 := inv_mul_cancel₀ hc0
  let ω : A →P[ℂ] ℂ :=
    { __ := ωL, monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
        (by rw [hωN, hω1, Complex.ofReal_one]) }
  obtain ⟨ξ, -, hξ⟩ := hπ ω hω1
  have hv : NormalScalar M (vectorFunctional M ξ) := continuous_vectorFunctional_ultraweak M ξ
  refine ⟨c • vectorFunctional M ξ, NormalScalar.smul hv c, ?_⟩
  intro x
  change c * vectorFunctional M ξ (π x) = p x
  rw [hξ x]
  change c * (c⁻¹ * p x) = p x
  rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

/-- The ordinary Jordan split is independent of any topology on the extension. -/
theorem exists_normal_extension_hermitian (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : RealizesStates M π)
    (f : A →L[ℂ] ℂ) (hf : ∀ x, f (star x) = star (f x)) :
    ∃ F : M.toStarSubalgebra →L[ℂ] ℂ, NormalScalar M F ∧ ExtendsScalar M π F f := by
  obtain ⟨p, m, hs, -, -⟩ := exists_jordan_split f hf
  obtain ⟨P, hP, hPext⟩ := exists_normal_extension_positive M π hπ p
  obtain ⟨N, hN, hNext⟩ := exists_normal_extension_positive M π hπ m
  refine ⟨P - N, hP.sub hN, fun a => ?_⟩
  rw [sub_apply, hPext a, hNext a, hs a]
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
private theorem hermitian_parts_sum (f : A →L[ℂ] ℂ) (x : A) :
    f x = hermitianPart f x + Complex.I * hermitianPart ((-Complex.I) • f) x := by
  simp only [hermitianPart_apply, smul_apply, smul_eq_mul, star_mul, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Every bounded scalar functional extends as a combination of extensions
of four positive functionals, each of which is realized by a vector. -/
theorem exists_normal_extension (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : RealizesStates M π) (f : A →L[ℂ] ℂ) :
    ∃ F : M.toStarSubalgebra →L[ℂ] ℂ, NormalScalar M F ∧ ExtendsScalar M π F f := by
  obtain ⟨P, hP, hPext⟩ := exists_normal_extension_hermitian M π hπ (hermitianPart f)
    (hermitianPart_map_star f)
  obtain ⟨Q, hQ, hQext⟩ := exists_normal_extension_hermitian M π hπ
    (hermitianPart ((-Complex.I) • f)) (hermitianPart_map_star _)
  refine ⟨P + Complex.I • Q, hP.add (hQ.smul Complex.I), fun a => ?_⟩
  rw [add_apply, smul_apply, hPext a, hQext a, smul_eq_mul, hermitian_parts_sum f a]

/-- Scalar extension on a represented enveloping algebra, with exact norm
and uniqueness. The assumptions are faithful representation, bounded WOT
density, and realization only of states by vectors. -/
theorem exists_unique_normal_extension (M : VonNeumannAlgebra H)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π)
    (hD : WOTBallDense M π) (hStates : RealizesStates M π) (f : A →L[ℂ] ℂ) :
    ∃! F : M.toStarSubalgebra →L[ℂ] ℂ, NormalScalar M F ∧ ExtendsScalar M π F f ∧ ‖F‖ = ‖f‖ := by
  obtain ⟨F, hF, hFext⟩ := exists_normal_extension M π hStates f
  exact ⟨F, ⟨hF, hFext, norm_eq_of_normal_extension M π hπ hD f F hF hFext⟩,
    fun G ⟨hG, hGext, _⟩ => normal_extension_unique M π hπ hD f hG hF hGext hFext⟩

end StateRealization

end ExpectationGap.OrdinaryScalarExtension
