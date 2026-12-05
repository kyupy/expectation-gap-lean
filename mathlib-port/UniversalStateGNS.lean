import OrdinaryStateLift
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.Linarith

/-!
# The faithful universal representation from all states

On the actual Mathlib Hilbert sum of the GNS spaces of all normalized
positive functionals, the coordinatewise GNS action is a unital star
homomorphism. Its concrete enveloping bicommutant contains an isometric
copy of the original algebra and realizes each state by a unit vector.
Bounded Kaplansky density is a separate input to ordinary extension.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder ENNReal Pointwise Topology
open Set

namespace ExpectationGap.UniversalStateGNS

open ConcreteVectorState OrdinaryScalarExtension OrdinaryStateLift

variable (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The actual index type of all normalized positive bounded functionals. -/
abbrev States := {p : A →P[ℂ] ℂ // p 1 = 1}

/-- The Hilbert space of the actual universal GNS representation. -/
abbrev HilbertSum :=
  lp (fun s : States A => s.val.toPositiveLinearMap.GNS) 2

private theorem norm_add_one_of_nonneg [Nontrivial A] {a : A} (ha : 0 ≤ a) :
    ‖a + 1‖ = ‖a‖ + 1 := by
  refine le_antisymm ((norm_add_le a 1).trans_eq (by rw [norm_one])) ?_
  have ha1 : (1 : A) ≤ a + 1 := by
    simpa only [add_zero, add_comm (1 : A) a] using add_le_add_right ha (1 : A)
  have hm : 1 ≤ ‖a + 1‖ := by
    simpa only [norm_one] using CStarAlgebra.norm_le_norm_of_le_of_nonneg ha1 zero_le_one
  have hpos : 0 ≤ a + 1 := add_nonneg ha zero_le_one
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap (a + 1) (norm_nonneg _) hpos).mp le_rfl
  have hle : a ≤ (algebraMap ℝ A) (‖a + 1‖ - 1) := by
    calc
      a = a + 1 - 1 := (add_sub_cancel_right a 1).symm
      _ ≤ (algebraMap ℝ A) ‖a + 1‖ - 1 := sub_le_sub_right h _
      _ = _ := by rw [map_sub, map_one]
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap a (sub_nonneg.mpr hm) ha).mpr hle
  linarith

/-- States norm positive elements. This proof is complex Hahn–Banach at
`a+1`, followed by the standard positivity criterion at the unit. -/
theorem exists_state_norming_nonneg [Nontrivial A] {a : A} (ha : 0 ≤ a) :
    ∃ p : States A, (p.val a).re = ‖a‖ := by
  obtain ⟨f, hfn, hf⟩ := exists_dual_vector' ℂ (a + 1)
  have h1 : ‖f 1‖ ≤ 1 := by simpa only [hfn, norm_one, one_mul] using f.le_opNorm 1
  have h2 : ‖f a‖ ≤ ‖a‖ := by simpa only [hfn, one_mul] using f.le_opNorm a
  have hr1 := (Complex.re_le_norm (f 1)).trans h1
  have hr2 := (Complex.re_le_norm (f a)).trans h2
  have he := congrArg Complex.re hf
  change (f (a + 1)).re = ‖a + 1‖ at he
  rw [map_add, Complex.add_re, norm_add_one_of_nonneg A ha] at he
  have hre : (f 1).re = 1 := by linarith
  have hra : (f a).re = ‖a‖ := by linarith
  have him : (f 1).im = 0 := by
    have hs : (f 1).im ^ 2 = 0 := by
      nlinarith [Complex.sq_norm_sub_sq_re (f 1), norm_nonneg (f 1)]
    exact sq_eq_zero_iff.mp hs
  have hf1 : f 1 = 1 := Complex.ext (by simpa only [Complex.one_re] using hre)
    (by simpa only [Complex.one_im] using him)
  let p : A →P[ℂ] ℂ :=
    { __ := f, monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
        (by rw [hfn, hf1, Complex.ofReal_one]) }
  exact ⟨⟨p, hf1⟩, hra⟩

private def stateRep (p : States A) : A →⋆ₐ[ℂ]
    (p.val.toPositiveLinearMap.GNS →L[ℂ] p.val.toPositiveLinearMap.GNS) :=
  p.val.toPositiveLinearMap.gnsStarAlgHom

private theorem diagonal_pointwise_bound (a : A) (v : HilbertSum A) (s : States A) :
    ‖stateRep A s a (v s)‖ ≤ ‖(((‖a‖ : ℝ) : ℂ) • v) s‖ := by
  change ‖stateRep A s a (v s)‖ ≤ ‖((‖a‖ : ℂ) • v s)‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
  exact ((stateRep A s a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le (stateRep A s) a) (norm_nonneg _))

private def diagonalVector (a : A) (v : HilbertSum A) : HilbertSum A :=
  ⟨fun s => stateRep A s a (v s),
    (lp.memℓp ((‖a‖ : ℂ) • v)).mono' (diagonal_pointwise_bound A a v)⟩

private def diagonalLinear (a : A) : HilbertSum A →ₗ[ℂ] HilbertSum A where
  toFun := diagonalVector A a
  map_add' := by
    intro v w
    apply lp.ext
    funext s
    change stateRep A s a (v s + w s) = stateRep A s a (v s) + stateRep A s a (w s)
    exact map_add _ _ _
  map_smul' := by
    intro c v
    apply lp.ext
    funext s
    change stateRep A s a (c • v s) = c • stateRep A s a (v s)
    exact map_smul _ _ _

private def diagonal (a : A) : HilbertSum A →L[ℂ] HilbertSum A :=
  (diagonalLinear A a).mkContinuous ‖a‖ fun v => by
    change ‖diagonalVector A a v‖ ≤ ‖a‖ * ‖v‖
    calc
      _ ≤ ‖(‖a‖ : ℂ) • v‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (diagonal_pointwise_bound A a v)
      _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]

@[simp] private theorem diagonal_apply (a : A) (v : HilbertSum A) (s : States A) :
    diagonal A a v s = stateRep A s a (v s) := rfl

/-- The unital star representation comprised of every normalized state's GNS
representation on the actual Hilbert sum, including arbitrary index sets. -/
def representation : A →⋆ₐ[ℂ] (HilbertSum A →L[ℂ] HilbertSum A) where
  toFun := diagonal A
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext s
    change stateRep A s 1 (v s) = v s
    rw [map_one, one_apply_eq_self]
  map_mul' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext s
    change stateRep A s (a * b) (v s) = stateRep A s a (stateRep A s b (v s))
    rw [map_mul, mul_apply_eq_comp]
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext s
    change stateRep A s 0 (v s) = 0
    rw [map_zero, zero_apply]
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext s
    change stateRep A s (a + b) (v s) = stateRep A s a (v s) + stateRep A s b (v s)
    rw [map_add, add_apply]
  commutes' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one (A := (HilbertSum A →L[ℂ] HilbertSum A)) c]
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext s
    change stateRep A s (algebraMap ℂ A c) (v s) = c • v s
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  map_star' := by
    intro a
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    calc
      ⟪u, diagonal A (star a) v⟫_ℂ = ∑' s, ⟪u s, stateRep A s (star a) (v s)⟫_ℂ := rfl
      _ = ∑' s, ⟪stateRep A s a (u s), v s⟫_ℂ := by
        apply tsum_congr
        intro s
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪diagonal A a u, v⟫_ℂ := rfl
      _ = ⟪u, (star (diagonal A a)) v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

@[simp] theorem representation_apply (a : A) (v : HilbertSum A) (s : States A) :
    representation A a v s = stateRep A s a (v s) := rfl

/-- The actual concrete star subalgebra of universally represented elements. -/
def represented : StarSubalgebra ℂ (HilbertSum A →L[ℂ] HilbertSum A) := (representation A).range

private def envelopeStar : StarSubalgebra ℂ (HilbertSum A →L[ℂ] HilbertSum A) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (represented A :
    Set (HilbertSum A →L[ℂ] HilbertSum A)) : Set (HilbertSum A →L[ℂ] HilbertSum A))

set_option maxHeartbeats 900000 in
private theorem coe_envelopeStar :
    (envelopeStar A : Set (HilbertSum A →L[ℂ] HilbertSum A)) =
      Set.centralizer (Set.centralizer (represented A : Set (HilbertSum A →L[ℂ] HilbertSum A))) := by
  unfold envelopeStar
  rw [StarSubalgebra.coe_centralizer_centralizer]
  have hstar : star (represented A : Set (HilbertSum A →L[ℂ] HilbertSum A)) =
      (represented A : Set (HilbertSum A →L[ℂ] HilbertSum A)) :=
    StarMemClass.star_coe_eq (represented A)
  rw [hstar, union_self]

/-- The concrete enveloping von Neumann algebra is the represented bicommutant. -/
def envelope : VonNeumannAlgebra (HilbertSum A) where
  toStarSubalgebra := envelopeStar A
  centralizer_centralizer' := by
    change (envelopeStar A : Set (HilbertSum A →L[ℂ] HilbertSum A)).centralizer.centralizer =
      (envelopeStar A : Set (HilbertSum A →L[ℂ] HilbertSum A))
    rw [coe_envelopeStar, Set.centralizer_centralizer_centralizer]

theorem coe_envelope :
    (envelope A : Set (HilbertSum A →L[ℂ] HilbertSum A)) =
      Set.centralizer (Set.centralizer (represented A : Set (HilbertSum A →L[ℂ] HilbertSum A))) :=
  coe_envelopeStar A

/-- The source homomorphism regarded as valued in the concrete envelope. -/
def inclusion : A →⋆ₐ[ℂ] (envelope A).toStarSubalgebra :=
  (representation A).codRestrict _ fun a => by
    change representation A a ∈ (envelope A : Set (HilbertSum A →L[ℂ] HilbertSum A))
    rw [coe_envelope]
    exact Set.subset_centralizer_centralizer (show representation A a ∈ represented A from ⟨a, rfl⟩)

@[simp] theorem inclusion_coe (a : A) : (inclusion A a).val = representation A a := rfl


/-- A single Mathlib GNS summand embeds isometrically in the universal sum. -/
def stateEmbedding (s : States A) : s.val.toPositiveLinearMap.GNS →ₗᵢ[ℂ] HilbertSum A := by
  classical
  let E (t : States A) := t.val.toPositiveLinearMap.GNS
  refine ⟨lp.lsingle (E := E) 2 s, fun v => ?_⟩
  change ‖lp.single (E := E) 2 s v‖ = ‖v‖
  exact lp.norm_single (E := E) (by norm_num : 0 < (2 : ℝ≥0∞)) s v

set_option maxHeartbeats 1500000 in
/-- Actual intertwining of each original GNS summand and the universal action. -/
theorem inclusion_intertwines_stateEmbedding (s : States A) (a : A)
    (v : s.val.toPositiveLinearMap.GNS) :
    (inclusion A a).val (stateEmbedding A s v) =
      stateEmbedding A s (stateRep A s a v) := by
  classical
  apply lp.ext
  funext t
  let E (w : States A) := w.val.toPositiveLinearMap.GNS
  change stateRep A t a (lp.single (E := E) 2 s v t) =
    lp.single (E := E) 2 s (stateRep A s a v) t
  by_cases ht : t = s
  · subst t
    simp only [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ ht, lp.single_apply_ne _ _ _ ht, map_zero]

set_option maxHeartbeats 3000000 in
/-- Actual isometric GNS copies give the state-vector realization premise of
ordinary scalar extension. -/
theorem inclusion_realizesStates : RealizesStates (envelope A) (inclusion A) := by
  apply realizesStates_of_GNS_embeddings (H := HilbertSum A) (A := A) (envelope A) (inclusion A)
  intro p hp
  let s : States A := ⟨p, hp⟩
  exact ⟨stateEmbedding A s, inclusion_intertwines_stateEmbedding A s⟩

set_option maxHeartbeats 1400000 in
/-- The actual universal representation of a unital C⋆-algebra is faithful.
All states are used only through the elementary norming-state argument. -/
theorem inclusion_injective : Function.Injective (inclusion A) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro a b _
    exact Subsingleton.elim a b
  have hker (a : A) (ha : inclusion A a = 0) : a = 0 := by
    have hzero : inclusion A (star a * a) = 0 := by
      calc
        _ = inclusion A (star a) * inclusion A a := map_mul (inclusion A) (star a) a
        _ = inclusion A (star a) * 0 := congrArg (fun b => inclusion A (star a) * b) ha
        _ = 0 := mul_zero _
    obtain ⟨p, hp⟩ := exists_state_norming_nonneg A (star_mul_self_nonneg a)
    let q : A →P[ℂ] ℂ := p.val
    have hq : q 1 = 1 := p.property
    obtain ⟨ξ, -, hξ⟩ := inclusion_realizesStates A q hq
    have hpzero : p.val (star a * a) = 0 := by
      have hc := congrArg (vectorFunctional (envelope A) ξ) hzero
      exact (hξ (star a * a)).symm.trans (hc.trans (map_zero _))
    have hn0 : ‖a‖ * ‖a‖ = 0 := by
      simpa only [hpzero, Complex.zero_re, CStarRing.norm_star_mul_self] using hp.symm
    exact norm_eq_zero.mp ((mul_eq_zero.mp hn0).elim id id)
  intro a b h
  have hsub : inclusion A (a - b) = 0 :=
    (map_sub (inclusion A) a b).trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp (hker (a - b) hsub)

end ExpectationGap.UniversalStateGNS
