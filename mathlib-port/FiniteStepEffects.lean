import SpectralEffectDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Module

/-!
# Finite orthogonal step approximation in a concrete von Neumann algebra

A selfadjoint operator belongs to the abelian von Neumann algebra given by
the bicommutant of its singleton. Each binary cut can therefore refine
the previous finite partition by intersecting its projections with the
cut and its complement. This uses neither Borel functional calculus
nor the bicommutant theorem.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Candidate2Steps

section Algebra

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable {ι : Type} [Fintype ι]

/-- A step effect with coefficients in the real unit interval. -/
structure StepData (A : Type*) [CStarAlgebra A] (ι : Type) [Fintype ι] where
  proj : ι → A
  coeff : ι → ℝ
  projection : ∀ i, IsStarProjection (proj i)
  orthogonal : Pairwise fun i j => proj i * proj j = 0
  sum_proj : ∑ i, proj i = 1
  coeff_nonneg : ∀ i, 0 ≤ coeff i
  coeff_le_one : ∀ i, coeff i ≤ 1

def StepData.value (d : StepData A ι) : A := ∑ i, d.coeff i • d.proj i

def StepData.map (d : StepData A ι) (f : A →⋆ₐ[ℂ] B) : StepData B ι where
  proj i := f (d.proj i)
  coeff := d.coeff
  projection i := (d.projection i).map f
  orthogonal := by
    intro i j hij
    rw [← map_mul, d.orthogonal hij, map_zero]
  sum_proj := by rw [← map_sum, d.sum_proj, map_one]
  coeff_nonneg := d.coeff_nonneg
  coeff_le_one := d.coeff_le_one

theorem StepData.value_map (d : StepData A ι) (f : A →⋆ₐ[ℂ] B) :
    (d.map f).value = f d.value := by
  let L := (f.restrictScalars ℝ).toAlgHom.toLinearMap
  change (∑ i, d.coeff i • L (d.proj i)) = L (∑ i, d.coeff i • d.proj i)
  rw [map_sum]
  simp only [map_smul]

/-- The rescaled coefficients of the selfadjoint step associated with an effect. -/
def StepData.centeredCoeff (d : StepData A ι) (i : ι) : ℝ :=
  2 * d.coeff i - 1

def StepData.centeredValue (d : StepData A ι) : A :=
  ∑ i, d.centeredCoeff i • d.proj i

theorem StepData.norm_centeredCoeff_le_one (d : StepData A ι) (i : ι) :
    ‖d.centeredCoeff i‖ ≤ 1 := by
  rw [StepData.centeredCoeff, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [d.coeff_nonneg i, d.coeff_le_one i]

theorem StepData.complex_norm_centeredCoeff_le_one (d : StepData A ι) (i : ι) :
    ‖(d.centeredCoeff i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact d.norm_centeredCoeff_le_one i

theorem StepData.centeredValue_eq (d : StepData A ι) :
    d.centeredValue = (2 : ℝ) • d.value - 1 := by
  simp only [StepData.centeredValue, StepData.centeredCoeff, StepData.value, sub_smul, one_smul,
    mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, d.sum_proj]

private theorem mul_reorder {p q r t : A} (h : Commute r q) :
    (p * q) * (r * t) = (p * r) * (q * t) := by
  calc
    _ = p * (q * r) * t := by simp only [mul_assoc]
    _ = _ := by rw [← h.eq]; simp only [mul_assoc]

private def splitProj (d : StepData A ι) (p : A) : ι ⊕ ι → A :=
  Sum.elim (fun i => p * d.proj i) (fun i => (1 - p) * d.proj i)

private def splitCoeff (d : StepData A ι) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i => (1 + d.coeff i) / 2) (fun i => d.coeff i / 2)

/-- Simultaneously split each old projection by a commuting projection and its complement. -/
def StepData.split (d : StepData A ι) {p : A} (hp : IsStarProjection p)
    (hc : ∀ i, Commute p (d.proj i)) : StepData A (ι ⊕ ι) where
  proj := splitProj d p
  coeff := splitCoeff d
  projection := by
    intro i
    cases i with
    | inl i => exact hp.mul (d.projection i) (hc i)
    | inr i => exact hp.one_sub.mul (d.projection i) ((Commute.one_left _).sub_left (hc i))
  orthogonal := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (p * d.proj i) * (p * d.proj j) = 0
        rw [mul_reorder (hc i), d.orthogonal (fun h => hij (congrArg Sum.inl h)), mul_zero]
      | inr j =>
        change (p * d.proj i) * ((1 - p) * d.proj j) = 0
        rw [mul_reorder ((Commute.one_left _).sub_left (hc i)), hp.mul_one_sub_self, zero_mul]
    | inr i =>
      cases j with
      | inl j =>
        change ((1 - p) * d.proj i) * (p * d.proj j) = 0
        rw [mul_reorder (hc i), hp.one_sub_mul_self, zero_mul]
      | inr j =>
        change ((1 - p) * d.proj i) * ((1 - p) * d.proj j) = 0
        rw [mul_reorder ((Commute.one_left _).sub_left (hc i)),
          d.orthogonal (fun h => hij (congrArg Sum.inr h)), mul_zero]
  sum_proj := by
    simp only [splitProj, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, d.sum_proj, mul_one, mul_one]
    abel
  coeff_nonneg := by
    rintro (i | i)
    · exact div_nonneg (add_nonneg zero_le_one (d.coeff_nonneg i)) zero_le_two
    · exact div_nonneg (d.coeff_nonneg i) zero_le_two
  coeff_le_one := by
    rintro (i | i)
    · change (1 + d.coeff i) / 2 ≤ 1
      linarith [d.coeff_le_one i]
    · change d.coeff i / 2 ≤ 1
      linarith [d.coeff_le_one i]

private theorem term_split (p q : A) (v : ℝ) :
    ((1 + v) / 2) • (p * q) + (v / 2) • ((1 - p) * q) =
      (1 / 2 : ℝ) • (p * q) + (1 / 2 : ℝ) • (v • q) := by
  have hf : (1 + v) / 2 = 1 / 2 + v / 2 := by ring
  have hf' : (1 / 2 : ℝ) * v = v / 2 := by ring
  have hq : p * q + (1 - p) * q = q := by rw [← add_mul]; simp
  rw [hf, add_smul, add_assoc, ← smul_add, hq, smul_smul, hf']

theorem StepData.value_split (d : StepData A ι) {p : A} (hp : IsStarProjection p)
    (hc : ∀ i, Commute p (d.proj i)) :
    (d.split hp hc).value = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • d.value := by
  simp only [StepData.value, StepData.split, splitProj, splitCoeff,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ((1 / 2 : ℝ) • (p * d.proj i) + (1 / 2 : ℝ) • (d.coeff i • d.proj i)) := by
      exact Finset.sum_congr rfl fun i _ => term_split p (d.proj i) (d.coeff i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        ← Finset.mul_sum, d.sum_proj, mul_one]

/-- A step effect at the stated norm distance, with projections commuting with the input. -/
def HasApprox (a : A) (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d : StepData A I), (∀ i, Commute a (d.proj i)) ∧
    ‖a - d.value‖ ≤ ε

theorem HasApprox.map {a : A} {ε : ℝ} (ha : HasApprox a ε) (f : A →⋆ₐ[ℂ] B)
    (hf : Function.Injective f) : HasApprox (f a) ε := by
  obtain ⟨I, hI, d, hc, hd⟩ := ha
  let : Fintype I := hI
  refine ⟨I, inferInstance, d.map f, fun i => (hc i).map f, ?_⟩
  rw [StepData.value_map, ← map_sub, NonUnitalStarAlgHom.norm_map f hf]
  exact hd

variable [PartialOrder A] [StarOrderedRing A]

/-- If every effect can be halved using a projection, and all projections
commute, the recursive approximants are orthogonal step effects. -/
theorem dyadic_approx_of_split (hcomm : ∀ p q : A, IsStarProjection p → IsStarProjection q → Commute p q)
    (hsplit : ∀ a : A, 0 ≤ a → a ≤ 1 →
      ∃ p : A, IsStarProjection p ∧ 0 ≤ a + a - p ∧ a + a - p ≤ 1)
    (n : ℕ) (a : A) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (d : StepData A I), ‖a - d.value‖ ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing a with
  | zero =>
    let d : StepData A PUnit :=
      ⟨fun _ => 1, fun _ => 0, fun _ => IsStarProjection.one A,
        fun i j hij => (hij (Subsingleton.elim i j)).elim, by simp,
        fun _ => le_rfl, fun _ => zero_le_one⟩
    refine ⟨PUnit, inferInstance, d, ?_⟩
    simpa [StepData.value, d] using (CStarAlgebra.norm_le_one_iff_of_nonneg a ha₀).2 ha₁
  | succ n ih =>
    obtain ⟨p, hp, hy₀, hy₁⟩ := hsplit a ha₀ ha₁
    obtain ⟨I, hI, d, hdist⟩ := ih (a + a - p) hy₀ hy₁
    let : Fintype I := hI
    let e := d.split hp (fun i => hcomm p (d.proj i) hp (d.projection i))
    refine ⟨I ⊕ I, inferInstance, e, ?_⟩
    have heq : a - e.value = (1 / 2 : ℝ) • (a + a - p - d.value) := by
      dsimp only [e]
      rw [StepData.value_split]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), pow_succ']
    exact mul_le_mul_of_nonneg_left hdist (by norm_num)

end Algebra

section Concrete

open Candidate2Spectral
attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def bicommutantCarrier (a : H →L[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ ({a} : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))

private theorem coe_bicommutantCarrier (a : H →L[ℂ] H) :
    (bicommutantCarrier a : Set (H →L[ℂ] H)) =
      (({a} : Set (H →L[ℂ] H)) ∪ star {a}).centralizer.centralizer :=
  StarSubalgebra.coe_centralizer_centralizer ℂ _

/-- Bicommutant of the star closure of a singleton, as a concrete von Neumann algebra. -/
def singletonBicommutant (a : H →L[ℂ] H) : VonNeumannAlgebra H where
  toStarSubalgebra := bicommutantCarrier a
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (bicommutantCarrier a : Set (H →L[ℂ] H))) =
      (bicommutantCarrier a : Set (H →L[ℂ] H))
    rw [coe_bicommutantCarrier, Set.centralizer_centralizer_centralizer]

theorem coe_singletonBicommutant (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) :
    (singletonBicommutant a : Set (H →L[ℂ] H)) = ({a} : Set _).centralizer.centralizer := by
  change (bicommutantCarrier a : Set (H →L[ℂ] H)) = _
  simp only [coe_bicommutantCarrier, Set.star_singleton, ha.star_eq, Set.union_self]

theorem self_mem_singletonBicommutant (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) :
    a ∈ singletonBicommutant a := by
  change a ∈ (singletonBicommutant a : Set _)
  rw [coe_singletonBicommutant a ha]
  exact Set.subset_centralizer_centralizer (Set.mem_singleton a)

theorem singletonBicommutant_le (S : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (haS : a ∈ S) :
    (singletonBicommutant a).toStarSubalgebra ≤ S.toStarSubalgebra := by
  intro x hx
  change x ∈ (singletonBicommutant a : Set _) at hx
  change x ∈ (S : Set _)
  rw [coe_singletonBicommutant a ha] at hx
  rw [← S.centralizer_centralizer]
  exact Set.centralizer_subset (Set.centralizer_subset (Set.singleton_subset_iff.mpr haS)) hx

theorem singletonBicommutant_commute (a : H →L[ℂ] H) (ha : IsSelfAdjoint a)
    (x y : (singletonBicommutant a).toStarSubalgebra) : Commute x y := by
  have hx : (x : H →L[ℂ] H) ∈ (singletonBicommutant a : Set _) := x.property
  have hy : (y : H →L[ℂ] H) ∈ (singletonBicommutant a : Set _) := y.property
  rw [coe_singletonBicommutant a ha] at hx hy
  have hh : ({a} : Set (H →L[ℂ] H)) ⊆ ({a} : Set (H →L[ℂ] H)).centralizer := by
    apply Set.singleton_subset_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    rfl
  exact Subtype.ext ((Set.mem_centralizer_iff.mp hx _ (Set.centralizer_subset hh hy)).symm)

private theorem effect_approx_commuting_range (W : VonNeumannAlgebra H)
    (hc : ∀ p q : W.toStarSubalgebra, Commute p q) (n : ℕ) (a : W.toStarSubalgebra)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : HasApprox a ((1 / 2 : ℝ) ^ n) := by
  have hs (x : W.toStarSubalgebra) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
      ∃ p : W.toStarSubalgebra, IsStarProjection p ∧ 0 ≤ x + x - p ∧ x + x - p ≤ 1 := by
    obtain ⟨p, hp, -, hy₀, hy₁⟩ := effect_split W x hx₀ hx₁
    exact ⟨p, hp, hy₀, hy₁⟩
  obtain ⟨I, hI, d, hd⟩ := dyadic_approx_of_split (fun p q _ _ => hc p q) hs n a ha₀ ha₁
  exact ⟨I, hI, d, fun i => hc a (d.proj i), hd⟩

/-- Every effect in a concrete von Neumann algebra has finite orthogonal
step approximants of dyadic operator-norm accuracy. -/
theorem effect_orthogonal_step_approx (S : VonNeumannAlgebra H) (n : ℕ) (a : S.toStarSubalgebra)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : HasApprox a ((1 / 2 : ℝ) ^ n) := by
  let x : H →L[ℂ] H := a
  have ha : IsSelfAdjoint x := .of_nonneg ha₀
  have hxW := self_mem_singletonBicommutant x ha
  have hWS := singletonBicommutant_le S ha a.property
  have hc := singletonBicommutant_commute x ha
  generalize hW : singletonBicommutant x = W at hxW hWS hc
  let b : W.toStarSubalgebra := ⟨x, hxW⟩
  let f : W.toStarSubalgebra →⋆ₐ[ℂ] S.toStarSubalgebra := StarSubalgebra.inclusion hWS
  have hf : Function.Injective f := StarSubalgebra.inclusion_injective hWS
  have h := effect_approx_commuting_range W hc n b ha₀ ha₁
  exact h.map f hf

/-- The signed spectral-grid output for selfadjoint contractions. Its coefficients
lie in `[-1,1]` and the norm bound is in the original concrete algebra. -/
theorem selfAdjoint_contraction_step_approx (S : VonNeumannAlgebra H) (n : ℕ)
    (a : S.toStarSubalgebra) (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (d : StepData S.toStarSubalgebra I),
      (∀ i, Commute a (d.proj i)) ∧ ‖a - d.centeredValue‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  let x : S.toStarSubalgebra := (1 / 2 : ℝ) • (a + 1)
  have hn' : algebraMap ℝ S.toStarSubalgebra ‖a‖ ≤ 1 := by
    simpa only [map_one] using algebraMap_mono S.toStarSubalgebra hn
  have hau : a ≤ 1 := (ha.le_algebraMap_norm_self _).trans hn'
  have hal : -1 ≤ a := (neg_le_neg hn').trans (ha.neg_algebraMap_norm_le_self _)
  have hx₀ : 0 ≤ x := smul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by simpa only [sub_neg_eq_add] using sub_nonneg.mpr hal)
  have hx₁ : x ≤ 1 := by
    calc
      _ ≤ (1 / 2 : ℝ) • ((1 : S.toStarSubalgebra) + 1) :=
        smul_le_smul_of_nonneg_left (add_le_add hau (le_rfl : (1 : S.toStarSubalgebra) ≤ 1)) (by norm_num)
      _ = _ := by module
  obtain ⟨I, hI, d, hc, hd⟩ := effect_orthogonal_step_approx S n x hx₀ hx₁
  let : Fintype I := hI
  have ha' : a = (2 : ℝ) • x - 1 := by dsimp only [x]; module
  refine ⟨I, inferInstance, d, ?_, ?_⟩
  · intro i
    rw [ha']
    exact ((hc i).smul_left (2 : ℝ)).sub_left (Commute.one_left _)
  · have heq : a - d.centeredValue = (2 : ℝ) • (x - d.value) := by
      rw [StepData.centeredValue_eq]
      dsimp only [x]
      module
    rw [heq, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hd zero_le_two

/-- A concrete selfadjoint contraction admits a finite step approximation
with exactly the error budget used in the finite pinching argument. -/
theorem selfAdjoint_contraction_step_approx_one_sixteenth (S : VonNeumannAlgebra H)
    (a : S.toStarSubalgebra) (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (d : StepData S.toStarSubalgebra I),
      (∀ i, Commute a (d.proj i)) ∧ ‖a - d.centeredValue‖ ≤ 1 / 16 := by
  obtain ⟨I, hI, d, hc, hd⟩ := selfAdjoint_contraction_step_approx S 5 a ha hn
  exact ⟨I, hI, d, hc, by norm_num at hd ⊢; exact hd⟩

end Concrete

end Candidate2Steps
