import WOTCompact
import RectangularObservation

/-!
# Compact balls of pointwise-WOT maps

We put pointwise WOT on the outer function space and use the genuine operator
norm on every value. The family may be arbitrary; neither separability nor a
normality assumption is used.
-/

open Set Topology

namespace ExpectationGap.PointwiseWOT

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Regard a bounded linear map into a concrete von Neumann algebra as an
ambient function with WOT-valued coordinates. -/
def ofBoundedLinearMap (M : VonNeumannAlgebra H) (T : A →L[ℂ] M.toStarSubalgebra) :
    A → (H →WOT[ℂ] H) := fun a => .ofCLM (T a : H →L[ℂ] H)

@[simp] theorem toCLM_ofBoundedLinearMap_apply (M : VonNeumannAlgebra H)
    (T : A →L[ℂ] M.toStarSubalgebra) (a : A) :
    (ofBoundedLinearMap M T a).toCLM = (T a : H →L[ℂ] H) := rfl

/-- The operator-norm ball as a subset of the space of all functions, with
linear structure imposed by the closed range of the linear-map coercion. -/
def pointwiseBall (M : VonNeumannAlgebra H) (C : ℝ) : Set (A → (H →WOT[ℂ] H)) :=
  {f | ∀ a, (f a).toCLM ∈ M ∧ ‖(f a).toCLM‖ ≤ C * ‖a‖} ∩
    Set.range ((↑) : (A →ₗ[ℂ] (H →WOT[ℂ] H)) → A → (H →WOT[ℂ] H))

/-- A genuine norm ball of bounded complex-linear maps into a concrete
von Neumann algebra is compact in pointwise WOT. -/
theorem isCompact_pointwiseBall (M : VonNeumannAlgebra H) (C : ℝ) :
    IsCompact (pointwiseBall (A := A) M C) := by
  apply IsCompact.inter_right
  · refine isCompact_pi_infinite (s := fun a : A =>
      {T : H →WOT[ℂ] H | T.toCLM ∈ M ∧ ‖T.toCLM‖ ≤ C * ‖a‖}) fun a => ?_
    simpa only [ContinuousLinearMapWOT.toCLM_zero, sub_zero] using
      ExpectationGapWOT.isCompact_vonNeumann_ball M 0 (C * ‖a‖)
  · exact LinearMap.isClosed_range_coe A (H →WOT[ℂ] H) (RingHom.id ℂ)

/-- Equivalently the compact set is the image of the usual norm ball of
continuous complex-linear maps with target the concrete algebra itself. -/
theorem mem_pointwiseBall_iff {M : VonNeumannAlgebra H} {C : ℝ} (hC : 0 ≤ C)
    {f : A → (H →WOT[ℂ] H)} :
    f ∈ pointwiseBall M C ↔
      ∃ T : A →L[ℂ] M.toStarSubalgebra, ‖T‖ ≤ C ∧ ofBoundedLinearMap M T = f := by
  constructor
  · rintro ⟨hf, ⟨L, rfl⟩⟩
    let L₀ : A →ₗ[ℂ] H →L[ℂ] H :=
      (ContinuousLinearMapWOT.linearEquiv ℂ).toLinearMap.comp L
    let N : Submodule ℂ (H →L[ℂ] H) := M.toStarSubalgebra.toSubalgebra.toSubmodule
    have hN (a : A) : L₀ a ∈ N := (hf a).1
    let L₁ : A →ₗ[ℂ] M.toStarSubalgebra := L₀.codRestrict N hN
    have hb (a : A) : ‖L₁ a‖ ≤ C * ‖a‖ := (hf a).2
    refine ⟨L₁.mkContinuous C hb, L₁.mkContinuous_norm_le hC hb, ?_⟩
    funext a
    exact ContinuousLinearMapWOT.ofCLM_toCLM (L a)
  · rintro ⟨T, hT, rfl⟩
    let N : Submodule ℂ (H →L[ℂ] H) := M.toStarSubalgebra.toSubalgebra.toSubmodule
    let L₀ : A →ₗ[ℂ] H →L[ℂ] H := N.subtype.comp T.toLinearMap
    let L : A →ₗ[ℂ] (H →WOT[ℂ] H) :=
      (ContinuousLinearMapWOT.linearEquiv ℂ).symm.toLinearMap.comp L₀
    refine ⟨fun a => ⟨(T a).property, T.le_of_opNorm_le hT a⟩, ⟨L, rfl⟩⟩

/-- A family version: every bound is imposed on the same point of the
product, with all coordinates available to a single compactness argument. -/
theorem isCompact_family_pointwiseBall {ι : Type*} {A H : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℂ (A i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (M : ∀ i, VonNeumannAlgebra (H i)) (C : ι → ℝ) :
    IsCompact {f : ∀ i, A i → (H i →WOT[ℂ] H i) | ∀ i, f i ∈ pointwiseBall (M i) (C i)} :=
  isCompact_pi_infinite fun i => isCompact_pointwiseBall (M i) (C i)

/-- Operator-norm inequalities measured by arbitrary WOT-continuous tests
are closed. This is used with finite matrix amplifications into genuine
operators on Hilbert space direct sums. -/
theorem isClosed_operatorTests {X ι : Type*} [TopologicalSpace X] {E K : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)] (test : ∀ i, X → (E i →WOT[ℂ] K i)) (R : ι → ℝ)
    (ht : ∀ i, Continuous (test i)) :
    IsClosed {x : X | ∀ i, ‖(test i x).toCLM‖ ≤ R i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    (ExpectationGapWOT.isCompact_opNorm_le (E := E i) (H := K i) (R i)).isClosed.preimage (ht i)

/-- Additional WOT-continuous operator norm tests can be imposed in one
compact set. No finite cardinality assumption is placed on the tests. -/
theorem isCompact_with_operatorTests {X ι : Type*} [TopologicalSpace X] {E K : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)] {S : Set X} (hS : IsCompact S)
    (test : ∀ i, X → (E i →WOT[ℂ] K i)) (R : ι → ℝ) (ht : ∀ i, Continuous (test i)) :
    IsCompact {x : X | x ∈ S ∧ ∀ i, ‖(test i x).toCLM‖ ≤ R i} :=
  hS.inter_right (isClosed_operatorTests test R ht)


section Rectangular

open ExpectationGap.RectangularObservation

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The rectangular amplification of a pointwise map evaluated on a fixed
input matrix, considered in the WOT on Hilbert-space block operators. -/
noncomputable def rectangularTest (B : Matrix m n A) (f : A → (H →WOT[ℂ] H)) :
    PiLp 2 (fun _ : n => H) →WOT[ℂ] PiLp 2 (fun _ : m => H) :=
  rectangleWOT fun i j => f (B i j)

omit [NormedAddCommGroup A] [NormedSpace ℂ A] in
/-- Every concrete rectangular matrix test is pointwise-WOT to WOT continuous. -/
theorem continuous_rectangularTest (B : Matrix m n A) :
    Continuous (rectangularTest (H := H) B) :=
  continuous_rectangleWOT.comp <| continuous_pi fun i => continuous_pi fun j =>
    continuous_apply (B i j)

end Rectangular

section ConcreteRange

open ExpectationGap.RectangularObservation

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The compact ball with every concrete finite rectangular amplification
inequality imposed. Both norms in each test are genuine norms of operators
on Hilbertian direct sums. -/
def rectangularBall (N : VonNeumannAlgebra G) (M : VonNeumannAlgebra H) (C : ℝ) :
    Set (N.toStarSubalgebra → (H →WOT[ℂ] H)) :=
  {f | f ∈ pointwiseBall M C ∧ ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) N.toStarSubalgebra),
    ‖(rectangularTest B f).toCLM‖ ≤ C * ‖rectangle fun i j => (B i j : G →L[ℂ] G)‖}

/-- Concrete rectangular CB norm balls are compact for pointwise WOT. -/
theorem isCompact_rectangularBall (N : VonNeumannAlgebra G) (M : VonNeumannAlgebra H) (C : ℝ) :
    IsCompact (rectangularBall N M C) := by
  unfold rectangularBall
  rw [Set.ofPred_and]
  apply IsCompact.inter_right (isCompact_pointwiseBall M C)
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun B => ?_
  change IsClosed ((rectangularTest (H := H) B) ⁻¹' {T :
    PiLp 2 (fun _ : Fin n => H) →WOT[ℂ] PiLp 2 (fun _ : Fin m => H) |
    ‖T.toCLM‖ ≤ C * ‖rectangle fun i j => (B i j : G →L[ℂ] G)‖})
  exact (isClosed_opNorm_le (E := PiLp 2 (fun _ : Fin n => H))
    (F := PiLp 2 (fun _ : Fin m => H)) _).preimage (continuous_rectangularTest B)

/-- A simultaneous compact product of bounded completely bounded maps,
with independent bounds in each coordinate. -/
theorem isCompact_family_rectangularBall {ι : Type*} (N : VonNeumannAlgebra G)
    (M : VonNeumannAlgebra H) (C : ι → ℝ) :
    IsCompact {f : ι → (N.toStarSubalgebra → (H →WOT[ℂ] H)) |
      ∀ i, f i ∈ rectangularBall N M (C i)} :=
  isCompact_pi_infinite fun i => isCompact_rectangularBall N M (C i)

end ConcreteRange

end ExpectationGap.PointwiseWOT
