import OrdinaryCornerInclusion

/-! Taking the concrete corners of a literal inclusion acts on the
same range Hilbert space. Both the original and the induced literal
inclusions are normal in the concrete ultraweak topologies. -/

noncomputable section
open ContinuousLinearMap
open scoped Topology

namespace ExpectationGap.LiteralCornerInclusion

open Candidate2AlgebraCorner Candidate2FiniteBranch OrdinaryCornerInclusion
open ConcreteVectorState
attribute [local instance] ConcreteVectorState.cstarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P N : VonNeumannAlgebra H) (hPN : P ≤ N)

/-- The literal identity on represented operators restricts the same
ultraweak coefficient to the smaller algebra. -/
theorem inclusion_normal :
    NormalMap P N (StarSubalgebra.inclusion (fun _ hx => hPN hx)) := by
  let _ : TopologicalSpace (WOTCarrier P) := ultraweakTopology P
  apply (continuous_ultraweak_rng_iff N).2
  intro x y
  exact continuous_ultraweakCoeff P x y

variable (p : P.toStarSubalgebra) (hp : IsStarProjection p)
abbrev originalInclusion : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
  StarSubalgebra.inclusion (fun _ hx => hPN hx)
local notation "i" => originalInclusion P N hPN
local notation "Cp" => corner P p hp
local notation "Cn" => corner N (i p) (hp.map i)

/-- Both operators in the membership implication act on the same
range, since the inclusion does not change the defining projection. -/
theorem literal_corner_le : Cp ≤ Cn := by
  intro T hT
  apply (mem_corner_iff_extend N (i p) (hp.map i) T).mpr
  exact hPN ((mem_corner_iff_extend P p hp T).mp hT)

/-- The induced corner inclusion has the same value as the literal
inclusion, by compressing an exact extension by zero. -/
theorem cornerInclusion_eq_literal :
    cornerInclusion N P i p hp =
      StarSubalgebra.inclusion
        (show (Cp).toStarSubalgebra ≤ (Cn).toStarSubalgebra from fun _ hx =>
          literal_corner_le P N hPN p hp hx) := by
  apply StarAlgHom.ext
  intro a
  apply Subtype.ext
  exact compressOp_extendOp (definingProjection P p hp) a.val

end ExpectationGap.LiteralCornerInclusion
