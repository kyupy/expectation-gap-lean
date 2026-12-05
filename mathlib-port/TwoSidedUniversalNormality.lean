import TwoSidedUniversalAverage
import ConcreteScalarOrderNormality

/-!
# Normality of the actual two-sided average

The uniform right-column decay theorem supplies both tests of the
signed concrete scalar criterion. This verifies ultraweak continuity
of each WOT right limit, including the second one taken on the
star-conjugate of the first. Both right stages use the same filter
chosen for the inclusion in TwoSidedUniversalAverage.
-/

open Filter
open scoped Topology CStarAlgebra

namespace ExpectationGap.TwoSidedUniversalNormality

open ColumnOrbit PointwiseWOT TwoSidedFloor TwoSidedUniversalAverage
open ConcreteVectorState OneSidedInclusionAverage
open NormalAveragingLimit ConcreteScalarOrderNormality

noncomputable section

attribute [local instance] ConcreteVectorState.cstarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : VonNeumannAlgebra H)
variable (hMN : M ≤ N)

local notation "P" => M.toStarSubalgebra
local notation "A" => N.toStarSubalgebra
local notation "FC" => RightColumn M.toStarSubalgebra
/-- The canonical inclusion acts on the very same represented operators. -/
abbrev canonicalInclusion : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
  StarSubalgebra.inclusion (fun _ hx => hMN hx)

local notation "Incl" => canonicalInclusion M N hMN

/-- A normal input's actual right-column limit is ultraweakly continuous.
This uses the signed scalar criterion, not an identification of complete
additivity with normality. -/
theorem rightNormalStability_for_inclusion (l : Filter FC) [l.NeBot] {C : ℝ} (hC : 0 ≤ C) :
    RightNormalStability (M := M) (N := N) Incl l C := by
  intro q R hq hnormal hlim
  have hcl : ClusterOfAverages l hMN q R :=
    clusterOfAverages_of_right_column_tendsto M N hMN q R hq hlim
  have hrow := rowAmplificationBound_of_rectangularBound M N q hq
  exact continuous_ultraweak_map_of_orderDecay N M R
    (tendsto_cluster_ultraweak_zero (l := atTop) (fun i => eventually_ge_atTop i)
      hMN q R hnormal hC hrow hcl)
    (tendsto_cluster_ultraweak_zero (l := atTop) (fun i => eventually_ge_atTop i)
      hMN q R hnormal hC hrow hcl)

/-- The three relevant outcomes are normal: the first right limit,
the second right limit, and the final Hermitian two-sided map. -/
theorem normal_commonColumnPair {l : Filter FC} [l.NeBot]
    {q : A →L[ℂ] P} {C : ℝ} (D : CommonColumnPair M N Incl l q C)
    (hC : 0 ≤ C) (hq : RectangularBound C (ofBoundedLinearMap M q))
    (hnormal : IsUltraweak M N q) :
    IsUltraweak M N D.right ∧ IsUltraweak M N D.dualRight ∧ IsUltraweak M N D.output := by
  have hs := rightNormalStability_for_inclusion M N hMN l hC
  have h₁ := hs q D.right hq hnormal D.rightLimit
  have h₂ := hs _ D.dualRight (rectangularBound_starConjugate M N D.rightCap)
    h₁.star_conjugate D.dualLimit
  exact ⟨h₁, h₂, h₂.star_conjugate.hermitian_part⟩

/-- A normal Hermitian tester with a spatial matrix floor and rectangular
bound yields a normal Hermitian bimodule map with the same floor and bound. -/
theorem exists_ultraweak_hermitian_bimodule_with_spatial_floor
    (q : A →L[ℂ] P) {C δ : ℝ} (hC : 0 ≤ C)
    (hq : RectangularBound C (ofBoundedLinearMap M q))
    (hnormal : IsUltraweak M N q) (hStar : ∀ x, q (star x) = star (q x))
    (hFloor : MatrixFloor Incl M.toStarSubalgebra.subtype q δ) :
    ∃ E : A →L[ℂ] P,
      LeftModuleMap Incl E ∧ RightModuleMap Incl E ∧
      (∀ x, E (star x) = star (E x)) ∧ RectangularBound C (ofBoundedLinearMap M E) ∧
      MatrixFloor Incl M.toStarSubalgebra.subtype E δ ∧ IsUltraweak M N E := by
  have hj : IsConcreteInclusion M N Incl := isConcreteInclusion_inclusion M N (fun _ hx => hMN hx)
  obtain ⟨l, hl, ⟨D⟩⟩ := exists_commonColumnPair M N Incl hj q hC hq
  let _ : l.NeBot := hl
  refine ⟨D.output, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact D.output_module.1
  · exact D.output_module.2
  · exact D.output_star
  · exact D.output_cap hC hq
  · exact D.output_floor hC hq hStar hFloor
  · exact (normal_commonColumnPair M N hMN D hC hq hnormal).2.2

end
end ExpectationGap.TwoSidedUniversalNormality
