import BoundedWOTScalarNormality
import DecreasingEffectsConverge
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual

/-! The concrete coefficient-norm closure is exactly the normal predual,
and its actual real weak topology is detected by pointwise complex evaluation
on the represented algebra. In particular weak-star compact sets of normal
functionals lift to genuinely weakly compact sets in the Banach predual. -/

noncomputable section
open Set Filter Topology
namespace ExpectationGap.ConcretePredualWeakTopology
open ConcretePredualDuality ConcreteVectorState
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] ConcreteVectorState.cstarAlgebra
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

abbrev predual (M : VonNeumannAlgebra H) := (coefficientSpan M).topologicalClosure

-- Give the standard Banach-space structure a short class-search path.
instance predualNormedGroup (M : VonNeumannAlgebra H) : NormedAddCommGroup (predual M) :=
  Submodule.normedAddCommGroup _
instance predualNormedSpace (M : VonNeumannAlgebra H) : NormedSpace ℂ (predual M) :=
  Submodule.normedSpace _
instance predualNormedRealSpace (M : VonNeumannAlgebra H) : NormedSpace ℝ (predual M) :=
  Submodule.normedSpace _

instance predualComplete (M : VonNeumannAlgebra H) : CompleteSpace (predual M) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem mem_predual_iff (M : VonNeumannAlgebra H) (f : M.toStarSubalgebra →L[ℂ] ℂ) :
    f ∈ predual M ↔ Continuous[ultraweakTopology M, inferInstance]
      (fun T : WOTCarrier M => f (wotToNorm M T)) := by
  constructor
  · exact ConcretePredualRepresentation.continuous_ultraweak_of_mem_coefficientSpan_closure M f
  · intro h
    apply ConcretePredualApproximation.mem_closure_of_mixed_bounds M f
    apply Candidate2BoundedWOTScalar.mixed_bounds_of_wotUnitBall M f
    let b := Candidate2BoundedWOTScalar.ballZero M
    have hb : Tendsto (fun t : Candidate2BoundedWOTScalar.UnitBall M => t.val) (𝓝 b)
        (@nhds _ (ultraweakTopology M) b.val) :=
      DecreasingEffects.tendsto_ultraweak_of_wot_of_bounded M (r := 1)
        (continuous_subtype_val.tendsto b) (.of_forall fun x => x.property)
    have hh := @Continuous.tendsto _ _ (ultraweakTopology M) _ _ h b.val
    exact hh.comp hb

/-- The dual of the completed coefficient span is evaluation on an actual
operator of the represented algebra, without an abstract trace-class quotient. -/
theorem dual_eq_evaluation (M : VonNeumannAlgebra H) (F : predual M →L[ℂ] ℂ) :
    ∃ T : M.toStarSubalgebra, ∀ g : predual M, F g=g.val T := by
  let i : coefficientSpan M →ₗ[ℂ] predual M :=
    Submodule.inclusion (Submodule.le_topologicalClosure _)
  have hg (x y : H) : ‖(F.toLinearMap.comp i) (atom M x y)‖ ≤ ‖F‖*‖x‖*‖y‖ := by
    calc
      _ ≤ ‖F‖*‖i (atom M x y)‖ := F.le_opNorm _
      _ ≤ ‖F‖*(‖x‖*‖y‖) := mul_le_mul_of_nonneg_left (norm_coefficient_le M x y) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨t,-,ht⟩ := exists_evaluation_of_atom_bound M (F.toLinearMap.comp i) (norm_nonneg F) hg
  refine ⟨t,?_⟩
  have hd : DenseRange i := by
    intro g
    rw [closure_subtype]
    have HR : Subtype.val '' range i = (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ)) := by
      ext f
      constructor
      · rintro ⟨_,⟨k,rfl⟩,rfl⟩
        exact k.property
      · intro hf
        exact ⟨i ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩,rfl⟩
    rw [HR]
    exact g.property
  refine hd.induction ?_ ?_
  · rintro _ ⟨g,rfl⟩
    exact ht g
  · exact isClosed_eq F.continuous ((ContinuousLinearMap.apply ℂ ℂ t).continuous.comp continuous_subtype_val)

/-- Every real dual functional is the real part of a single complex
evaluation, so this also covers convex or fixed-point arguments over ℝ. -/
theorem real_dual_eq_evaluation (M : VonNeumannAlgebra H) (L : predual M →L[ℝ] ℝ) :
    ∃ T : M.toStarSubalgebra, ∀ g : predual M, L g=(g.val T).re := by
  obtain ⟨T,hT⟩ := dual_eq_evaluation M (StrongDual.extendRCLike (𝕜 := ℂ) (F := predual M) L)
  refine ⟨T,fun g => ?_⟩
  rw [← hT]
  exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L g).symm

/-- Complex evaluation continuity yields continuity for the full real
weak topology, along any parameter space. -/
theorem continuous_toWeak_of_eval (M : VonNeumannAlgebra H) {X : Type*} [TopologicalSpace X]
    (f : X → predual M) (hf : ∀ T : M.toStarSubalgebra, Continuous (fun x => (f x).val T)) :
    Continuous (fun x => toWeakSpace ℝ (predual M) (f x)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro L
  obtain ⟨T,hT⟩ := real_dual_eq_evaluation M L
  change Continuous (fun x => L (f x))
  simp only [hT]
  exact Complex.continuous_re.comp (hf T)

/-- Compact lifting directly from the ambient weak-star topology, assuming
only that each cluster functional on the specified set is normal. -/
theorem compact_lift_normal_set (M : VonNeumannAlgebra H)
    (K : Set (WeakDual ℂ M.toStarSubalgebra)) (hK : IsCompact K)
    (hn : ∀ f ∈ K, Continuous[ultraweakTopology M, inferInstance]
        (fun T : WOTCarrier M => f.toStrongDual (wotToNorm M T))) :
    IsCompact ((toWeakSpace ℝ (predual M)) ''
      {g : predual M | StrongDual.toWeakDual g.val ∈ K}) := by
  let f (x : K) : predual M := ⟨x.val.toStrongDual,(mem_predual_iff M x.val.toStrongDual).2 (hn x.val x.property)⟩
  have hc : Continuous (fun x : K => toWeakSpace ℝ (predual M) (f x)) :=
    continuous_toWeak_of_eval M f (fun T => (WeakDual.eval_continuous T).comp continuous_subtype_val)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  convert isCompact_range hc using 1
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨StrongDual.toWeakDual g.val,hg⟩,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨f k,k.property,rfl⟩

end ExpectationGap.ConcretePredualWeakTopology
#print axioms ExpectationGap.ConcretePredualWeakTopology.compact_lift_normal_set
