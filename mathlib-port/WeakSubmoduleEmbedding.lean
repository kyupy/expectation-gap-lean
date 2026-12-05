import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Hahn--Banach identifies a normed subspace's intrinsic weak topology
with the topology it inherits from the ambient weak space. -/

noncomputable section
open Topology

namespace ExpectationGap.WeakSubmoduleEmbedding

variable {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup J] [NormedSpace ℝ J]

def weakMap (f : E →L[ℝ] J) (x : WeakSpace ℝ E) : WeakSpace ℝ J :=
  toWeakSpace ℝ J (f ((toWeakSpace ℝ E).symm x))

theorem continuous_weakMap (f : E →L[ℝ] J) : Continuous (weakMap f) :=
  WeakBilin.continuous_of_continuous_eval _ fun a =>
    WeakBilin.eval_continuous _ (a.comp f)

def weakSubtype (p : Submodule ℝ E) : WeakSpace ℝ ↥p → WeakSpace ℝ E :=
  weakMap p.subtypeL

theorem isEmbedding_weakSubtype (p : Submodule ℝ E) :
    Topology.IsEmbedding (weakSubtype p) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩,?_⟩
  · exact continuous_iff_le_induced.mp (continuous_weakMap _)
  · apply continuous_id_iff_le.mp
    let t := TopologicalSpace.induced (weakSubtype p) (inferInstance : TopologicalSpace (WeakSpace ℝ E))
    have hcont_a (g : StrongDual ℝ E) : Continuous[t,inferInstance]
        (fun x : WeakSpace ℝ ↥p => g ((toWeakSpace ℝ E).symm (weakSubtype p x))) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ E).flip g).comp continuous_induced_dom
    let _ : TopologicalSpace (WeakSpace ℝ ↥p) := t
    have h : ∀ g : StrongDual ℝ ↥p, Continuous[t,inferInstance]
        (fun x : WeakSpace ℝ ↥p => g ((toWeakSpace ℝ ↥p).symm x)) := by
      intro g
      obtain ⟨a,ha,_⟩ := exists_extension_norm_eq p g
      have heq (x : WeakSpace ℝ ↥p) :
          a ((toWeakSpace ℝ E).symm (weakSubtype p x)) =
            g ((toWeakSpace ℝ ↥p).symm x) := by
        exact ha ((toWeakSpace ℝ ↥p).symm x)
      simpa only [heq] using hcont_a a
    exact WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ ↥p).flip h
  · intro x y h
    apply (toWeakSpace ℝ ↥p).symm.injective
    apply Subtype.ext
    exact (toWeakSpace ℝ E).injective h

end ExpectationGap.WeakSubmoduleEmbedding
#print axioms ExpectationGap.WeakSubmoduleEmbedding.isEmbedding_weakSubtype
