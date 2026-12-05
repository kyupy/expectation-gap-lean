import ProjectionCompleteAdditivity
import Mathlib.Analysis.Convex.Hull

/-! Every point of the weak-star closed convex unitary orbit is completely
additive on projections. The witnesses and sums use the original represented
algebra, not an abstract assumption of measure compactness. -/

noncomputable section
open Set Filter Topology
open scoped Classical ComplexOrder InnerProductSpace
namespace ExpectationGap.YeadonProjectionHull
open YeadonUniformProjectionDecay ConcretePredualWeakTopology
open InfiniteProjectionCorner ConcreteVectorState CentralSupport
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Definitionally the same closed orbit hull as `WeakStarStateOrbit.weakStarHull`
at `StrongDual.toWeakDual f`, expressed without a dependence on state positivity. -/
abbrev hull {A : Type*} [CStarAlgebra A] (f : A →L[ℂ] ℂ) : Set (WeakDual ℂ A) :=
  closure (convexHull ℝ (range fun u : unitary A => StrongDual.toWeakDual (UnitaryDualAction.dualAction u f)))

set_option backward.isDefEq.respectTransparency false in
private theorem norm_le_on_hull {A : Type*} [CStarAlgebra A] (f : A →L[ℂ] ℂ)
    (g : WeakDual ℂ A) (hg : g ∈ hull f) (T : A)
    {c : ℝ} (h : ∀ u : unitary A, ‖UnitaryDualAction.dualAction u f T‖ ≤ c) : ‖g T‖ ≤ c := by
  let E : WeakDual ℂ A →ₗ[ℝ] ℂ :=
    { toFun := fun v => v T
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K : Set (WeakDual ℂ A) := E ⁻¹' Metric.closedBall 0 c
  have hk : IsClosed K := Metric.isClosed_closedBall.preimage (WeakDual.eval_continuous T)
  have hcv : Convex ℝ K := (convex_closedBall _ _).linear_preimage E
  let orbit (u : unitary A) : WeakDual ℂ A := StrongDual.toWeakDual (UnitaryDualAction.dualAction u f)
  have hOK : range orbit ⊆ K := by
    rintro _ ⟨u,rfl⟩
    change dist (UnitaryDualAction.dualAction u f T) 0 ≤ c
    exact (dist_zero_right _).trans_le (h u)
  have hCK : convexHull ℝ (range orbit) ⊆ K := convexHull_min hOK hcv
  have hm : closure (convexHull ℝ (range orbit)) ⊆ K := closure_minimal hCK hk
  have hh := hm hg
  change dist (g T) 0 ≤ c at hh
  simpa only [dist_zero_right] using hh

theorem tendsto_zero_of_mem_hull {ι : Type*} [Preorder ι]
    (M : VonNeumannAlgebra H) (hf : IsFinite M 1)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) (hn : f ∈ predual M)
    {g : WeakDual ℂ M.toStarSubalgebra} (hg : g ∈ hull f)
    (p : ι → M.toStarSubalgebra) (hp : ∀ i, IsStarProjection (p i))
    (ha : Antitone p) (hlb : IsGLB (range p) 0) :
    Tendsto (fun i => g (p i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform eventually_ge_atTop M hf f hn p hp ha hlb (half_pos hε)] with i hi
  rw [dist_zero_right]
  exact (norm_le_on_hull f g hg (p i) fun u => (hi u).le).trans_lt (half_lt_self hε)

/-- For a set of disjoint represented projections the unconditional
scalar sum is its value on the genuine closed join. -/
theorem hasSum_cover_of_mem_hull (M : VonNeumannAlgebra H) (hf : IsFinite M 1)
    (f : M.toStarSubalgebra →L[ℂ] ℂ) (hn : f ∈ predual M)
    {g : WeakDual ℂ M.toStarSubalgebra} (hg : g ∈ hull f)
    (C : Set (H →L[ℂ] H)) (hm : C ⊆ M) (hp : ∀ x ∈ C, IsStarProjection x)
    (ho : C.Pairwise fun x y => x*y=0) :
    HasSum (fun x : C => g ⟨x.val,hm x.property⟩)
      (g ⟨coverProjection C,coverProjection_mem M hm⟩) :=
  ProjectionCompleteAdditivity.hasSum_cover_of_decay M g.toStrongDual C hm hp ho
    (tendsto_zero_of_mem_hull M hf f hn hg)

end ExpectationGap.YeadonProjectionHull
#print axioms ExpectationGap.YeadonProjectionHull.hasSum_cover_of_mem_hull
