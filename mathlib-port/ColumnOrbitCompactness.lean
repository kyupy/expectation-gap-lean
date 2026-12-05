import CompactPointwiseOperatorMaps
import ColumnAveragingContinuity
import MinimallyInvariantOrbit

/-!
# A compact joint orbit for right column averaging

The finite-column formula induces a continuous semigroup action on a
product of pointwise-WOT function spaces. For a family in concrete
rectangular CB balls, the one remaining analytic hypothesis is
preservation of the same finite rectangular norm inequalities under
each normalized column. No assumption of normality is made.
-/

open Set Topology
open scoped BigOperators

namespace ExpectationGap.ColumnOrbit

open ColumnAveraging PointwiseWOT RectangularObservation MinimalOrbit

/-- A finite column equipped with the exact normalization Σ aᵢ* aᵢ = 1.
All finite cardinalities are allowed, and the product of the index types
serves as the index for composition. -/
structure RightColumn (P : Type*) [Ring P] [StarRing P] where
  Index : Type
  finite : Fintype Index
  entry : Index → P
  normalized : letI := finite; ∑ i : Index, star (entry i) * entry i = 1

attribute [instance] RightColumn.finite

namespace RightColumn

variable {P : Type*} [Ring P] [StarRing P]

/-- The identity column. -/
def one : RightColumn P :=
  ⟨Unit, inferInstance, fun _ => 1, by simp⟩

/-- The normalized column for performing a first and b second. -/
def prod (a b : RightColumn P) : RightColumn P :=
  ⟨a.Index × b.Index, inferInstance, fun ij => a.entry ij.1 * b.entry ij.2, by
    change (∑ ij : a.Index × b.Index, star (a.entry ij.1 * b.entry ij.2) *
      (a.entry ij.1 * b.entry ij.2)) = 1
    rw [Fintype.sum_prod_type_right, ← b.normalized]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      (∑ i, star (a.entry i * b.entry j) * (a.entry i * b.entry j)) =
          ∑ i, star (b.entry j) * ((star (a.entry i) * a.entry i) * b.entry j) := by
        simp only [star_mul, mul_assoc]
      _ = star (b.entry j) * b.entry j := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, a.normalized, one_mul]⟩

@[simp] theorem prod_entry (a b : RightColumn P) (ij : a.Index × b.Index) :
    (a.prod b).entry ij = a.entry ij.1 * b.entry ij.2 := rfl

end RightColumn

section Concrete

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : VonNeumannAlgebra G} {M : VonNeumannAlgebra H}

local notation "PW" => N.toStarSubalgebra → (H →WOT[ℂ] H)
local notation "FC" => RightColumn M.toStarSubalgebra

variable (j : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)

/-- Pointwise WOT form of the right column action along the unital embedding j. -/
noncomputable def step (a : FC) : PW → PW :=
  rightAction (fun i x => x * j (star (a.entry i)))
    (fun i => (a.entry i : H →L[ℂ] H))

theorem step_toCLM_apply (a : FC) (f : PW) (x : N.toStarSubalgebra) :
    (step j a f x).toCLM =
      ∑ i : a.Index, (f (x * j (star (a.entry i)))).toCLM * (a.entry i : H →L[ℂ] H) := rfl

theorem continuous_step (a : FC) : Continuous (step j a) :=
  continuous_rightAction _ _

/-- The algebraic composition is valid on all functions: no linearity,
norm bound or normality of the function is needed. -/
theorem step_prod (a b : FC) (f : PW) :
    step j b (step j a f) = step j (a.prod b) f := by
  have hmul (x y : M.toStarSubalgebra) :
      ((x * y : M.toStarSubalgebra) : H →L[ℂ] H) = (x : H →L[ℂ] H) * (y : H →L[ℂ] H) := rfl
  funext x
  apply ContinuousLinearMapWOT.toCLM_injective
  simp only [step_toCLM_apply]
  change _ = ∑ ij : a.Index × b.Index,
    (f (x * j (star (a.entry ij.1 * b.entry ij.2)))).toCLM *
      ((a.entry ij.1 * b.entry ij.2 : M.toStarSubalgebra) : H →L[ℂ] H)
  simp only [Fintype.sum_prod_type_right, Finset.sum_mul, star_mul, map_mul, hmul, mul_assoc]

/-- The unit column leaves every function fixed. -/
theorem step_one (f : PW) : step j (RightColumn.one : FC) f = f := by
  funext x
  apply ContinuousLinearMapWOT.toCLM_injective
  simp [step_toCLM_apply, RightColumn.one]

/-- Every finite rectangular amplification inequality, with genuine
operator norms on the two Hilbertian direct sums. -/
def RectangularBound (C : ℝ) (f : PW) : Prop :=
  ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) N.toStarSubalgebra),
    ‖(rectangularTest B f).toCLM‖ ≤ C * ‖rectangle fun i k => (B i k : G →L[ℂ] G)‖

private theorem norm_rectangle_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) :
    ‖rectangle (fun _ _ : Fin 1 => T)‖ = ‖T‖ := by
  have hn (u : PiLp 2 (fun _ : Fin 1 => K)) : ‖u‖ = ‖u (0 : Fin 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  let B := rectangle (fun _ _ : Fin 1 => T)
  have he (u : PiLp 2 (fun _ : Fin 1 => K)) : (B u) (0 : Fin 1) = T (u (0 : Fin 1)) := by
    simp [B]
  apply le_antisymm
  · refine B.opNorm_le_bound (norm_nonneg _) fun u => ?_
    rw [hn (B u), he, hn u]
    exact T.le_opNorm _
  · refine T.opNorm_le_bound (norm_nonneg B) fun x => ?_
    let u : PiLp 2 (fun _ : Fin 1 => K) := WithLp.toLp 2 (fun _ => x)
    simpa only [hn (B u), he, hn u] using B.le_opNorm u

omit [CompleteSpace H] in
/-- The 1 × 1 block test is exactly the original pointwise norm bound. -/
theorem RectangularBound.pointwise {C : ℝ} {f : PW} (hf : RectangularBound C f)
    (x : N.toStarSubalgebra) : ‖(f x).toCLM‖ ≤ C * ‖x‖ := by
  have h := hf 1 1 (fun _ _ => x)
  change ‖rectangle (fun _ _ : Fin 1 => (f x).toCLM)‖ ≤
    C * ‖rectangle (fun _ _ : Fin 1 => (x : G →L[ℂ] G))‖ at h
  change ‖(f x).toCLM‖ ≤ C * ‖(x : G →L[ℂ] G)‖
  simpa only [norm_rectangle_one] using h

/-- This isolates exactly the matrix estimate still needed: a normalized
column acting on a map in a bounded ball satisfies the very same rectangular
bound. No separate closedness, range, linearity, scalar bound, or normality
hypothesis on the averaged map is part of this property. -/
def PreservesRectangularBound : Prop :=
  ∀ (a : FC) (C : ℝ) (f : PW), f ∈ rectangularBall N M C →
    RectangularBound C (step j a f)

/-- Rectangular bound preservation is sufficient for preservation of the
whole compact ball: the column formula supplies range and linearity, and
the genuine 1 × 1 estimate is the ordinary bound. -/
theorem step_mem_rectangularBall {C : ℝ} {f : PW} (a : FC)
    (hf : f ∈ rectangularBall N M C) (hr : RectangularBound C (step j a f)) :
    step j a f ∈ rectangularBall N M C := by
  refine ⟨⟨?_, ?_⟩, hr⟩
  · intro x
    exact ⟨rightAction_mem M _ _ (fun i => (a.entry i).property) f
      (fun x => (hf.1.1 x).1) x, hr.pointwise x⟩
  · obtain ⟨L, hL⟩ := hf.1.2
    rw [← hL]
    refine ⟨{ toFun := step j a L, map_add' := ?_, map_smul' := ?_ }, rfl⟩
    · intro x y
      apply ContinuousLinearMapWOT.toCLM_injective
      simp only [step_toCLM_apply, ContinuousLinearMapWOT.toCLM_add, add_mul, map_add,
        Finset.sum_add_distrib]
    · intro c x
      apply ContinuousLinearMapWOT.toCLM_injective
      simp only [step_toCLM_apply, ContinuousLinearMapWOT.toCLM_smul, smul_mul_assoc,
        map_smul, Finset.smul_sum, RingHom.id_apply]

variable {τ : Type*}

/-- One column acts on every map in the family simultaneously. -/
noncomputable def familyStep (a : FC) (f : τ → PW) : τ → PW :=
  fun t => step j a (f t)

theorem continuous_familyStep (a : FC) : Continuous (familyStep (τ := τ) j a) :=
  continuous_pi fun t => (continuous_step j a).comp (continuous_apply t)

/-- The original orbit uses a single common column for all coordinates. -/
noncomputable def familyOrbit (f : τ → PW) : Set (τ → PW) :=
  Set.range fun a : FC => familyStep j a f

theorem mem_familyOrbit_self (f : τ → PW) : f ∈ familyOrbit j f :=
  ⟨RightColumn.one, funext fun t => step_one j (f t)⟩

theorem invariant_familyOrbit (f : τ → PW) :
    Invariant (familyStep j) (familyOrbit j f) := by
  intro b g
  rintro ⟨a, rfl⟩
  exact ⟨a.prod b, funext fun t => (step_prod j a b (f t)).symm⟩

/-- Separate continuity of the column steps makes the original orbit's
closure invariant, with no averaging or fixed-point assumption. -/
theorem invariant_closure_familyOrbit (f : τ → PW) :
    Invariant (familyStep j) (closure (familyOrbit j f)) :=
  fun a => (invariant_familyOrbit j f a).closure (continuous_familyStep j a)

/-- The compactness of the simultaneous closed orbit uses only the same
exact rectangular bound for each normalized column. -/
theorem isCompact_closure_familyOrbit (hstep : PreservesRectangularBound j)
    (C : τ → ℝ) (f : τ → PW) (hf : ∀ t, f t ∈ rectangularBall N M (C t)) :
    IsCompact (closure (familyOrbit j f)) := by
  apply (isCompact_family_rectangularBall N M C).closure_of_subset
  rintro g ⟨a, rfl⟩ t
  exact step_mem_rectangularBall j a (hf t) (hstep a (C t) (f t) (hf t))

/-- A single compact minimal invariant set of simultaneous orbit cluster
points. This is a minimal-set statement, not an assertion that any limit
is modular or normal. -/
theorem exists_minimal_closed_familyOrbit (hstep : PreservesRectangularBound j)
    (C : τ → ℝ) (f : τ → PW) (hf : ∀ t, f t ∈ rectangularBall N M (C t)) :
    ∃ K ⊆ closure (familyOrbit j f), IsCompact K ∧ IsMinimalInvariant (familyStep j) K :=
  exists_minimalInvariant (familyStep j)
    ⟨f, subset_closure (mem_familyOrbit_self j f)⟩
    (isCompact_closure_familyOrbit j hstep C f hf) isClosed_closure
    (invariant_closure_familyOrbit j f)

end Concrete

end ExpectationGap.ColumnOrbit
