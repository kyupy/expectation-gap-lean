import UnitaryDualAction
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.WeakDual

/-! The weak-star closed unitary orbit hull of any state consists of
states, is invariant under conjugation, and is compact. Normality of
its limit states is a separate, finite-algebra step. -/
noncomputable section
open Set Topology
open scoped ComplexOrder
set_option maxHeartbeats 900000

namespace ExpectationGap.WeakStarStateOrbit
open ExpectationGap.UnitaryDualAction

variable {A : Type*} [CStarAlgebra A]

def stateSet : Set (WeakDual ℂ A) :=
  { f | f 1 = 1 } ∩ ⋂ x : A, {f | 0 ≤ f (star x * x)}

theorem isClosed_stateSet : IsClosed (stateSet : Set (WeakDual ℂ A)) := by
  apply (isClosed_eq (WeakDual.eval_continuous 1) continuous_const).inter
  exact isClosed_iInter fun x => isClosed_le continuous_const (WeakDual.eval_continuous (star x * x))

theorem convex_stateSet : Convex ℝ (stateSet : Set (WeakDual ℂ A)) := by
  let eval (x : A) : WeakDual ℂ A →ₗ[ℝ] ℂ :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change Convex ℝ (eval 1 ⁻¹' ({1} : Set ℂ) ∩ ⋂ x : A, eval (star x * x) ⁻¹' Ici 0)
  exact ((convex_singleton (1 : ℂ)).linear_preimage (eval 1)).inter
    (convex_iInter fun x => (convex_Ici (0 : ℂ)).linear_preimage (eval (star x * x)))

def wsAction (u : unitary A) (f : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual (dualAction u f.toStrongDual)

@[simp] theorem wsAction_apply (u : unitary A) (f : WeakDual ℂ A) (x : A) :
    wsAction u f x = f (star u.val * x * u.val) :=
  dualAction_apply u f.toStrongDual x

theorem continuous_wsAction (u : unitary A) : Continuous (wsAction u) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro x
  change Continuous (fun f : WeakDual ℂ A => wsAction u f x)
  simp only [wsAction_apply]
  exact WeakDual.eval_continuous _

theorem wsAction_state (u : unitary A) {f : WeakDual ℂ A} (hf : f ∈ stateSet) :
    wsAction u f ∈ stateSet := by
  refine ⟨?_,mem_iInter.mpr fun x => ?_⟩
  · change wsAction u f 1 = 1
    rw [wsAction_apply,mul_one,Unitary.star_mul_self_of_mem u.property]
    exact hf.1
  · change 0 ≤ wsAction u f (star x * x)
    rw [wsAction_apply]
    have hx := mem_iInter.mp hf.2 (x * u.val)
    change 0 ≤ f (star (x * u.val) * (x * u.val)) at hx
    simpa only [star_mul,mul_assoc] using hx

def weakStarHull (f : WeakDual ℂ A) : Set (WeakDual ℂ A) :=
  closure (convexHull ℝ (Set.range fun u : unitary A => wsAction u f))

theorem hull_subset_states {f : WeakDual ℂ A} (hf : f ∈ stateSet) :
    weakStarHull f ⊆ stateSet :=
  closure_minimal (convexHull_min (by rintro _ ⟨u,rfl⟩; exact wsAction_state u hf) convex_stateSet)
    isClosed_stateSet

private theorem convex_dualBall (r : ℝ) :
    Convex ℝ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) r) := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb hab
  have hx' : ‖x.toStrongDual‖ ≤ r := by
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hx
  have hy' : ‖y.toStrongDual‖ ≤ r := by
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hy
  have hn : ‖(a • x + b • y : WeakDual ℂ A).toStrongDual‖ ≤ r := by
    change ‖a • x.toStrongDual + b • y.toStrongDual‖ ≤ r
    calc
      _ ≤ ‖a • x.toStrongDual‖ + ‖b • y.toStrongDual‖ := norm_add_le _ _
      _ = a * ‖x.toStrongDual‖ + b * ‖y.toStrongDual‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = r := by rw [← add_mul,hab,one_mul]
  simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hn

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem isCompact_weakStarHull (f : WeakDual ℂ A) : IsCompact (weakStarHull f) := by
  let r : ℝ := ‖f.toStrongDual‖
  let B : Set (WeakDual ℂ A) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) r
  have hcB : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℂ A) r
  have hclB : IsClosed B := WeakDual.isClosed_closedBall (0 : StrongDual ℂ A) r
  have hc : Convex ℝ B := convex_dualBall r
  have hO : (Set.range fun u : unitary A => wsAction u f) ⊆ B := by
    rintro _ ⟨u,rfl⟩
    change dist (dualAction u f.toStrongDual) 0 ≤ r
    rw [dist_zero_right, LinearIsometry.norm_map]
  have hK : weakStarHull f ⊆ B := closure_minimal (convexHull_min hO hc) hclB
  exact hcB.of_isClosed_subset isClosed_closure hK

theorem mapsTo_hull (f : WeakDual ℂ A) (u : unitary A) :
    MapsTo (wsAction u) (weakStarHull f) (weakStarHull f) := by
  intro g hg
  let L : WeakDual ℂ A →ₗ[ℝ] WeakDual ℂ A :=
    { toFun := wsAction u
      map_add' := by
        intro a b
        apply WeakDual.toStrongDual.injective
        exact map_add (dualAction u) a.toStrongDual b.toStrongDual
      map_smul' := by
        intro c a
        apply WeakDual.toStrongDual.injective
        exact (dualAction u).toLinearMap.map_smul_of_tower c a.toStrongDual }
  have hL (x : WeakDual ℂ A) : L x = wsAction u x := rfl
  let O := Set.range fun v : unitary A => wsAction v f
  have hO : L '' O ⊆ O := by
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    refine ⟨u*v,?_⟩
    apply WeakDual.toStrongDual.injective
    exact dualAction_mul u v f.toStrongDual
  have hC : L '' convexHull ℝ O ⊆ convexHull ℝ O := by
    rw [L.image_convexHull]
    exact convexHull_mono hO
  have hC' : wsAction u '' convexHull ℝ O ⊆ convexHull ℝ O := by
    conv_lhs => rw [show wsAction u = L from funext fun x => (hL x).symm]
    exact hC
  exact closure_mono hC' ((continuous_wsAction u).continuousOn.image_closure ⟨g,hg,rfl⟩)

theorem mem_hull (f : WeakDual ℂ A) : f ∈ weakStarHull f := by
  apply subset_closure
  apply subset_convexHull
  refine ⟨1,?_⟩
  apply WeakDual.toStrongDual.injective
  exact dualAction_one f.toStrongDual

end ExpectationGap.WeakStarStateOrbit
#print axioms ExpectationGap.WeakStarStateOrbit.isCompact_weakStarHull
#print axioms ExpectationGap.WeakStarStateOrbit.mapsTo_hull
#print axioms ExpectationGap.WeakStarStateOrbit.hull_subset_states
