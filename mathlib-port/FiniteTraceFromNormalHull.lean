import ConcretePredualWeakTopology
import ConcretePredualConjugation
import WeakStarStateOrbit
import WeakFixedPoint
import InvariantStateTrace
import ConcreteNormalJordan

/-! If the weak-star closed convex conjugacy hull of one normal state
consists of normal functionals, a fixed state in it is a normal trace.
The finite-algebra proof of that hypothesis is a separate module. -/
noncomputable section
open Set Topology
open scoped ComplexOrder

namespace ExpectationGap.FiniteTraceFromNormalHull
open ConcretePredualWeakTopology ConcretePredualConjugation
open UnitaryDualAction WeakStarStateOrbit
open ConcreteVectorState ConcretePredualDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

private abbrev WD (M : VonNeumannAlgebra H) := WeakDual ℂ M.toStarSubalgebra
private abbrev Fn (M : VonNeumannAlgebra H) := M.toStarSubalgebra →L[ℂ] ℂ

private def Lift (M : VonNeumannAlgebra H) (K : Set (WD M)) : Set (predual M) :=
  {g | StrongDual.toWeakDual g.val ∈ K}

private def liftLinear (M : VonNeumannAlgebra H) : predual M →ₗ[ℝ] WD M where
  toFun g := StrongDual.toWeakDual g.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem lift_convex (M : VonNeumannAlgebra H) (K : Set (WD M)) (hK : Convex ℝ K) :
    Convex ℝ (Lift M K) := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb hab
  change liftLinear M (a • x + b • y) ∈ K
  rw [map_add, map_smul, map_smul]
  have hx' : liftLinear M x ∈ K := hx
  have hy' : liftLinear M y ∈ K := hy
  exact convex_iff_add_mem.mp hK hx' hy' ha hb hab

private def action (M : VonNeumannAlgebra H) (u : unitary M.toStarSubalgebra) :
    predual M →ₗᵢ[ℝ] predual M :=
  restrictReal (predual M) (preserves_predual M) u

private theorem action_invariant (M : VonNeumannAlgebra H) (a : WD M)
    (u : unitary M.toStarSubalgebra) :
    MapsTo (action M u) (Lift M (weakStarHull a)) (Lift M (weakStarHull a)) := by
  intro f hf
  change wsAction u (StrongDual.toWeakDual f.val) ∈ weakStarHull a
  exact mapsTo_hull a u hf

set_option maxHeartbeats 700000 in
private theorem exists_fixed_in_lift (M : VonNeumannAlgebra H) (a : WD M)
    (hn : ∀ f ∈ weakStarHull a, Candidate2ConcreteNormalJordan.IsUltraweak M f.toStrongDual) :
    ∃ g ∈ Lift M (weakStarHull a), ∀ u, action M u g = g := by
  have ha := mem_hull a
  let g₀ : predual M := ⟨a.toStrongDual, (mem_predual_iff M a.toStrongDual).mpr (hn a ha)⟩
  have hnonempty : (Lift M (weakStarHull a)).Nonempty := ⟨g₀,ha⟩
  have hconv : Convex ℝ (Lift M (weakStarHull a)) :=
    lift_convex M _ ((convex_convexHull ℝ _).closure)
  have hcompact : IsCompact ((toWeakSpace ℝ (predual M)) '' Lift M (weakStarHull a)) :=
    compact_lift_normal_set M _ (isCompact_weakStarHull a) hn
  have h1 (f : predual M) : action M 1 f = f := restrictReal_one _ _ f
  have hm (u v : unitary M.toStarSubalgebra) (f : predual M) :
      action M (u*v) f = action M u (action M v f) := restrictReal_mul _ _ u v f
  exact ExpectationGap.WeakFixedPoint.exists_common_fixed (action M)
    h1 hm _ hnonempty hconv hcompact (action_invariant M a)

private theorem trace_of_fixed (M : VonNeumannAlgebra H) (g : predual M)
    (hfix : ∀ u, action M u g = g) :
    ∀ x y : M.toStarSubalgebra, g.val (x * y) = g.val (y * x) := by
  apply InvariantStateTrace.commutes_of_conjugation_invariant g.val.toLinearMap
  intro u x
  have h : (action M (star u) g).val x = g.val x :=
    congrArg (fun f : predual M => f.val x) (hfix (star u))
  change (restrictReal (predual M) (preserves_predual M) (star u) g).val x = g.val x at h
  rwa [restrictReal_apply,dualAction_apply,Unitary.coe_star,star_star] at h

private theorem positive_of_state (M : VonNeumannAlgebra H) (f : Fn M)
    (hf : StrongDual.toWeakDual f ∈ stateSet)
    (x : M.toStarSubalgebra) (hx : 0 ≤ x) : 0 ≤ f x := by
  obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  exact mem_iInter.mp hf.2 b

set_option maxHeartbeats 800000 in
theorem exists_trace_of_normal_hull (M : VonNeumannAlgebra H)
    (φ : M.toStarSubalgebra →P[ℂ] ℂ) (hφ₁ : φ 1 = 1)
    (hn : ∀ f ∈ weakStarHull (StrongDual.toWeakDual (φ : Fn M)),
      Candidate2ConcreteNormalJordan.IsUltraweak M f.toStrongDual) :
    ∃ τ : M.toStarSubalgebra →P[ℂ] ℂ, (∀ a b, τ (a * b) = τ (b * a)) ∧
      τ 1 = 1 ∧ Candidate2ConcreteNormalJordan.IsUltraweak M τ := by
  let a : WD M := StrongDual.toWeakDual (φ : Fn M)
  obtain ⟨g,hg,hfix⟩ := exists_fixed_in_lift M a hn
  have ha : a ∈ stateSet :=
    ⟨hφ₁, mem_iInter.mpr fun x => φ.map_nonneg (star_mul_self_nonneg x)⟩
  have hgs : StrongDual.toWeakDual g.val ∈ stateSet := hull_subset_states ha hg
  let τ : M.toStarSubalgebra →P[ℂ] ℂ := PositiveContinuousLinearMap.mk₀ g.val
    (positive_of_state M g.val hgs)
  have ht : ∀ a b, τ (a*b) = τ (b*a) := trace_of_fixed M g hfix
  have hu : τ 1 = 1 := hgs.1
  have hnτ : Candidate2ConcreteNormalJordan.IsUltraweak M τ :=
    (mem_predual_iff M g.val).mp g.property
  exact ⟨τ,ht,hu,hnτ⟩

end ExpectationGap.FiniteTraceFromNormalHull
#print axioms ExpectationGap.FiniteTraceFromNormalHull.exists_trace_of_normal_hull
