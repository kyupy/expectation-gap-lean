import WOTCompact
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Relative support and bounded modular sign commutation

The support argument uses a KMS shift for an element and separately for
its adjoint, not a trace identity. The bounded sign argument is the
Hilbert-operator version of NormalAntiIntertwining and the sign
commutation algebra in NormalModularCutoffAlgebra. Its remaining
analytic input is the signed pair of modular resolvent intertwinings,
including the positivity and dense source range of their sums.
-/

open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace ExpectationGap.RelativeSignCommutation

noncomputable section

section Support

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The positive functional detects zero on positive elements of eAe;
no faithfulness outside the support is imposed. -/
def FaithfulOnCorner (ρ : A →ₚ[ℂ] ℂ) (e : A) : Prop :=
  ∀ x : A, 0 ≤ x → e * x * e = x → ρ x = 0 → x = 0

/-- The KMS boundary identity for one fixed analytic element and shift. -/
def ShiftIdentity (ψ : A → ℂ) (a aShift : A) : Prop :=
  ∀ x : A, ψ (a * x) = ψ (x * aShift)

/-- Testing the off-support KMS equation at the adjoint of the
off-support factor removes the factor by corner faithfulness. -/
theorem support_off_diagonal_zero (ρ : A →ₚ[ℂ] ℂ) (ψ : A → ℂ)
    {e s : A} (he : IsSelfAdjoint e) (hs : IsSelfAdjoint s)
    (hse : e * s = s) (hsq : s * s = e) (hρ : FaithfulOnCorner ρ e)
    (hpolar : ∀ x, ψ x = ρ (s * x)) {a aShift : A} (hshift : ShiftIdentity ψ a aShift) :
    e * a * (1 - e) = 0 := by
  have hse' : s * e = s := by
    simpa only [star_mul, he.star_eq, hs.star_eq] using congrArg star hse
  have hk : s * (1 - e) = 0 := by rw [mul_sub, mul_one, hse', sub_self]
  have hzero (x : A) : ψ ((1 - e) * x) = 0 := by
    rw [hpolar, ← mul_assoc, hk, zero_mul, map_zero]
  let z := s * a * (1 - e)
  have hzL : e * z = z := by
    change e * (s * a * (1 - e)) = _
    rw [← mul_assoc, ← mul_assoc, hse]
  have hzR : star z * e = star z := by
    simpa only [star_mul, he.star_eq] using congrArg star hzL
  have htest : ψ (a * ((1 - e) * star z)) = 0 := by
    rw [hshift ((1 - e) * star z), mul_assoc, hzero]
  have htest' : ρ (z * star z) = 0 := by
    rw [hpolar] at htest
    simpa only [z, mul_assoc] using htest
  have hzprod : z * star z = 0 := hρ _ (mul_star_self_nonneg _)
    (by rw [← mul_assoc, hzL, mul_assoc, hzR]) htest'
  have hzz : z = 0 := mul_star_self_eq_zero.mp hzprod
  calc
    e * a * (1 - e) = s * z := by
      simp only [z, ← mul_assoc, hsq]
    _ = 0 := by rw [hzz, mul_zero]

/-- Independent KMS shifts for a and a* imply commutation with the
support. No analyticity assertion for arbitrary a is implicit here. -/
theorem support_commutes_of_shift_pair (ρ : A →ₚ[ℂ] ℂ) (ψ : A → ℂ)
    {e s : A} (he : IsSelfAdjoint e) (hs : IsSelfAdjoint s)
    (hse : e * s = s) (hsq : s * s = e) (hρ : FaithfulOnCorner ρ e)
    (hpolar : ∀ x, ψ x = ρ (s * x)) {a aShift aStarShift : A}
    (hshift : ShiftIdentity ψ a aShift) (hstarShift : ShiftIdentity ψ (star a) aStarShift) :
    Commute e a := by
  have hL := support_off_diagonal_zero ρ ψ he hs hse hsq hρ hpolar hshift
  have hR : (1 - e) * a * e = 0 := by
    have hh := support_off_diagonal_zero ρ ψ he hs hse hsq hρ hpolar hstarShift
    simpa only [star_mul, star_sub, star_one, star_star, he.star_eq, star_zero, ← mul_assoc]
      using congrArg star hh
  change e * a = a * e
  calc
    e * a = e * a * e + e * a * (1 - e) := by noncomm_ring
    _ = e * a * e := by rw [hL, add_zero]
    _ = (1 - e) * a * e + e * a * e := by rw [hR, zero_add]
    _ = a * e := by noncomm_ring

omit [PartialOrder A] [StarOrderedRing A] in
/-- A bimodule map transports the ordinary state KMS identity to the
relative KMS identity for its scalar composition. No trace is used. -/
theorem relative_shift_of_bimodule {P : Type*} [CStarAlgebra P]
    (φ : P → ℂ) (j : P →⋆ₐ[ℂ] A) (S : A → P)
    (hL : ∀ p x, S (j p * x) = p * S x) (hR : ∀ x p, S (x * j p) = S x * p)
    {p pShift : P} (hShift : ShiftIdentity φ p pShift) :
    ShiftIdentity (φ ∘ S) (j p) (j pShift) := by
  intro x
  simpa only [Function.comp_def, hL, hR] using hShift (S x)

omit [PartialOrder A] [StarOrderedRing A] in
/-- If e commutes with an element, commutation of a supported sign
with its e-corner already gives commutation in the original algebra. -/
theorem supported_sign_commutes_of_corner {s e a : A}
    (hse : s * e = s) (hes : e * s = s) (he : Commute e a)
    (hs : Commute s (e * a * e)) : Commute s a := by
  have hl : s * (e * a * e) = s * a := by
    rw [← mul_assoc, ← mul_assoc, hse, mul_assoc, ← he.eq, ← mul_assoc, hse]
  have hr : (e * a * e) * s = a * s := by
    rw [mul_assoc, hes, he.eq, mul_assoc, hes]
  exact hl.symm.trans (hs.eq.trans hr)

end Support

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open ContinuousLinearMap

/-- Heterogeneous version of the Gram argument for positive
anti-intertwiners. Only density of the source range is needed. -/
theorem anti_intertwiner_vanishes (B : F →L[ℂ] F) (C : E →L[ℂ] E) (L : E →L[ℂ] F)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hDense : DenseRange C)
    (hanti : -(B.comp L) = L.comp C) : L = 0 := by
  let P := L.adjoint.comp L
  let Q := L.adjoint.comp (B.comp L)
  have hP : 0 ≤ P := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self L)
  have hQ : 0 ≤ Q := nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hB).adjoint_conj L)
  have hPQ : P.comp C = -Q := by
    change (L.adjoint.comp L).comp C = _
    rw [comp_assoc, ← hanti, comp_neg]
  have hs : IsSelfAdjoint (P.comp C) := by rw [hPQ]; exact (IsSelfAdjoint.of_nonneg hQ).neg
  have hcomm : Commute P C := by
    change P.comp C = C.comp P
    rw [← hs.adjoint_eq, adjoint_comp, (IsSelfAdjoint.of_nonneg hP).adjoint_eq,
      (IsSelfAdjoint.of_nonneg hC).adjoint_eq]
  have hzero : P.comp C = 0 := le_antisymm
    (hPQ.symm ▸ neg_nonpos.mpr hQ) (Commute.mul_nonneg hP hC hcomm)
  have hPzero : P = 0 := by
    apply ContinuousLinearMap.ext
    exact congr_fun (hDense.equalizer P.continuous (0 : E →L[ℂ] E).continuous
      (by simp only [Function.comp_def, ← ContinuousLinearMap.comp_apply, hzero, zero_apply]))
  have hn := L.norm_adjoint_comp_self
  change ‖P‖ = _ at hn
  rw [hPzero, norm_zero] at hn
  exact norm_eq_zero.mp ((mul_eq_zero.mp hn.symm).elim id id)

/-- The negative eigensector of the target involution gives a positive
anti-intertwiner, hence vanishes on the range of W. -/
theorem fixed_by_bounded_signed_intertwining (B V : F →L[ℂ] F)
    (C : E →L[ℂ] E) (W : E →L[ℂ] F) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDense : DenseRange C) (hV : V.comp V = 1) (hComm : V.comp B = B.comp V)
    (hW : (B.comp V).comp W = W.comp C) : V.comp W = W := by
  have hBW : B.comp W = (V.comp W).comp C := by
    have h := congrArg (fun T : E →L[ℂ] F => V.comp T) hW
    have hvbv : V.comp (B.comp V) = B := by
      rw [← comp_assoc, hComm, comp_assoc, hV, one_def, comp_id]
    change V.comp ((B.comp V).comp W) = V.comp (W.comp C) at h
    rw [← comp_assoc V (B.comp V), hvbv, ← comp_assoc V W C] at h
    exact h
  have hanti : -(B.comp (W - V.comp W)) = (W - V.comp W).comp C := by
    rw [comp_sub, sub_comp, hBW, ← comp_assoc B V W, hW, neg_sub]
  exact (sub_eq_zero.mp (anti_intertwiner_vanishes B C _ hB hC hDense hanti)).symm

/-- Exact analytic interface: two bounded resolvent intertwinings, a
positive representation of their sums, and dense range of the source sum.
The sums here omit the harmless factor 1/2. -/
theorem fixed_by_resolvent_sums (B V T₁ T₂ : F →L[ℂ] F)
    (C R₁ R₂ : E →L[ℂ] E) (W : E →L[ℂ] F)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hDense : DenseRange C)
    (hV : V.comp V = 1) (hComm : V.comp B = B.comp V)
    (hTarget : T₁ + T₂ = B.comp V) (hSource : R₁ + R₂ = C)
    (h₁ : T₁.comp W = W.comp R₁) (h₂ : T₂.comp W = W.comp R₂) : V.comp W = W := by
  apply fixed_by_bounded_signed_intertwining B V C W hB hC hDense hV hComm
  rw [← hTarget, ← hSource, add_comp, comp_add, h₁, h₂]

end Hilbert

section ResolvedDomain

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

open ContinuousLinearMap

/-- The positivity test for the real part of a modular resolvent.
The analytic domain identities say that y=Yx and Δy are in the
operator domain, x=y+Δ²y, and Bx=Δy. -/
theorem nonneg_of_resolvent_square_form (B : E →L[ℂ] E)
    (hB : IsSelfAdjoint B) (Dom : Set E) (Δ Y : E → E)
    (hy : ∀ x, Y x ∈ Dom) (hdy : ∀ x, Δ (Y x) ∈ Dom)
    (hpos : ∀ y ∈ Dom, 0 ≤ RCLike.re ⟪Δ y, y⟫_ℂ)
    (hDecomp : ∀ x, x = Y x + Δ (Δ (Y x))) (hAct : ∀ x, B x = Δ (Y x)) :
    0 ≤ B := by
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hB, fun x => ?_⟩)
  change 0 ≤ RCLike.re ⟪B x, x⟫_ℂ
  have he := congrArg (fun z => RCLike.re ⟪Δ (Y x), z⟫_ℂ) (hDecomp x)
  change RCLike.re ⟪Δ (Y x), x⟫_ℂ = RCLike.re ⟪Δ (Y x), Y x + Δ (Δ (Y x))⟫_ℂ at he
  rw [hAct, he, inner_add_right, map_add]
  apply add_nonneg (hpos _ (hy x))
  rw [inner_re_symm (𝕜 := ℂ)]
  exact hpos _ (hdy x)

omit [CompleteSpace E] in
/-- Injectivity of the modular operator on its domain also gives
injectivity of the bounded real-part transform. -/
theorem injective_of_resolvent_square_form (B : E →L[ℂ] E) (Dom : Set E) (Δ Y : E → E)
    (hΔ0 : Δ 0 = 0) (hΔinj : ∀ y ∈ Dom, Δ y = 0 → y = 0)
    (hy : ∀ x, Y x ∈ Dom)
    (hDecomp : ∀ x, x = Y x + Δ (Δ (Y x))) (hAct : ∀ x, B x = Δ (Y x)) :
    Function.Injective B := by
  have hf (x : E) (hx : B x = 0) : x = 0 := by
    have h := hΔinj (Y x) (hy x) ((hAct x).symm.trans hx)
    calc
      x = Y x + Δ (Δ (Y x)) := hDecomp x
      _ = 0 := by simp only [h, hΔ0, zero_add]
  intro x y h
  exact sub_eq_zero.mp (hf _ (by rw [map_sub, h, sub_self]))

/-- Positive injective bounded transforms have dense range, so no
surjectivity of the modular bounded transform is being assumed. -/
theorem denseRange_of_nonneg_injective (C : E →L[ℂ] E) (hC : 0 ≤ C)
    (hinj : Function.Injective C) : DenseRange C := by
  have hker : C.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hAdj : IsSelfAdjoint C := IsSelfAdjoint.of_nonneg hC
  let K := C.range.topologicalClosure
  have hclosed : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace K := hclosed.completeSpace_coe
  have horth : Kᗮ = ⊥ := by
    change C.range.topologicalClosureᗮ = ⊥
    rw [Submodule.orthogonal_closure, hAdj.isStarNormal.orthogonal_range, hker]
  have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun Z : Submodule ℂ E => (Z : Set E)) htop

/-- Resolvent formulas on the positive and negative eigensectors give
the total signed resolvent sum without any unbounded sign calculus. -/
theorem sum_of_sector_formulas (T₁ T₂ R₁ R₂ V Pplus Pminus : F →L[ℂ] F)
    (hDiff : Pplus - Pminus = V)
    (hT₁ : T₁ = R₁.comp Pplus - R₂.comp Pminus) (hT₂ : T₂ = R₂.comp Pplus - R₁.comp Pminus) :
    T₁ + T₂ = (R₁ + R₂).comp V := by
  rw [hT₁, hT₂, ← hDiff, comp_sub, add_comp, add_comp]
  abel

end ResolvedDomain

section WeakClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- After verifying paired KMS shifts on a WOT-dense family, ordinary
closedness of a commutant supplies commutation on its closure. -/
theorem commutes_of_wot_closure (e : H →L[ℂ] H)
    {s : Set (H →WOT[ℂ] H)} (hs : ∀ T ∈ s, Commute e T.toCLM)
    {x : H →L[ℂ] H} (hx : ContinuousLinearMapWOT.ofCLM x ∈ closure s) : Commute e x := by
  let E := {T : H →WOT[ℂ] H | T.toCLM ∈ Set.centralizer ({e} : Set (H →L[ℂ] H))}
  have hE : IsClosed E := ExpectationGapWOT.isClosed_commutant _
  have hSub : s ⊆ E := by
    intro T hT
    change ∀ a ∈ ({e} : Set (H →L[ℂ] H)), a * T.toCLM = T.toCLM * a
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact (hs T hT).eq
  have h := closure_minimal hSub hE hx
  change ∀ a ∈ ({e} : Set (H →L[ℂ] H)), a * x = x * a at h
  exact h e (Set.mem_singleton e)

end WeakClosure

section CyclicImages

variable {A P E F : Type*} [Monoid A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open ContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
/-- In a support corner, the target vector is separating. Agreement
of the implemented sign conjugation on the cyclic images of P then
gives commutation with all included elements. -/
theorem sign_commutes_of_fixed_cyclic_images (s : A) (hs : s * s = 1) (includeP : P → A)
    (ξ : A → F) (hξ : Function.Injective ξ) (η : P → E)
    (V : F →L[ℂ] F) (W : E →L[ℂ] F) (hVW : V.comp W = W)
    (hW : ∀ p, W (η p) = ξ (includeP p))
    (hV : ∀ p, V (ξ (includeP p)) = ξ (s * includeP p * s)) :
    ∀ p, Commute s (includeP p) := by
  intro p
  have h := DFunLike.congr_fun hVW (η p)
  change V (W (η p)) = W (η p) at h
  rw [hW p, hV p] at h
  have hh := hξ h
  change s * includeP p = includeP p * s
  calc
    s * includeP p = (s * includeP p) * (s * s) := by rw [hs, mul_one]
    _ = (s * includeP p * s) * s := (mul_assoc _ _ _).symm
    _ = includeP p * s := by rw [hh]

/-- The remaining analytic input is a concrete pair of intertwinings for
the shifted modular inverses, with the indicated positive sum identities.
For the intended application ξ is the separating GNS vector orbit in
the support corner, W is the bounded embedding of the smaller orbit,
and V implements conjugation by the sign. -/
theorem sign_commutes_of_resolvent_sums (s : A) (hs : s * s = 1) (includeP : P → A)
    (ξ : A → F) (hξ : Function.Injective ξ) (η : P → E)
    (B V T₁ T₂ : F →L[ℂ] F) (C R₁ R₂ : E →L[ℂ] E) (W : E →L[ℂ] F)
    (hW : ∀ p, W (η p) = ξ (includeP p))
    (hAct : ∀ p, V (ξ (includeP p)) = ξ (s * includeP p * s))
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hDense : DenseRange C)
    (hV : V.comp V = 1) (hComm : V.comp B = B.comp V)
    (hTarget : T₁ + T₂ = B.comp V) (hSource : R₁ + R₂ = C)
    (h₁ : T₁.comp W = W.comp R₁) (h₂ : T₂.comp W = W.comp R₂) :
    ∀ p, Commute s (includeP p) :=
  sign_commutes_of_fixed_cyclic_images s hs includeP ξ hξ η V W
    (fixed_by_resolvent_sums B V T₁ T₂ C R₁ R₂ W hB hC hDense hV hComm hTarget hSource h₁ h₂)
    hW hAct

end CyclicImages

end
end ExpectationGap.RelativeSignCommutation
