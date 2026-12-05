import RelativeJordanCommutation
import PositiveSignCompression

/-! A normal Hermitian unital bimodule map onto a range with a faithful normal
functional yields a normal expectation. Compression by e+s uses its positive
scalar sign; there is no globally chosen family of compatible signs. -/
open Set ContinuousLinearMap
open scoped ComplexOrder Topology
namespace ExpectationGap.FaithfulRetractionExpectation
open Candidate2FiniteBranch ConcreteVectorState Candidate2ConcreteNormalJordan

noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem exists_normal_expectation (P : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (φ : P.toStarSubalgebra →P[ℂ] ℂ) (hnφ : IsUltraweak P φ)
    (hfφ : ∀ x, 0 ≤ x → φ x=0 → x=0) (hφ1 : φ 1≠0)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (S : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hn : NormalMap N P S)
    (hStar : ∀ x, S (star x)=star (S x)) (hL : ∀ p x, S (j p*x)=p*S x)
    (hR : ∀ x p, S (x*j p)=S x*p) (h1 : S 1=1) :
    ∃ E : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      Statement.IsExpectation j E ∧ NormalMap N P E := by
  have hF : φ.toContinuousLinearMap.comp S ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h 1
    change φ (S 1)=0 at hh
    exact hφ1 (h1 ▸ hh)
  obtain ⟨ρ,e,s,he,hs,hes,hss,hE,hS,hpolar,-,heL,-,-⟩ :=
    RelativeJordanCommutation.exists_commuting_polar P N φ hnφ hfφ j S hn hStar hL hR hF
  exact PositiveSignCompression.exists_normal_expectation P N φ hfφ j S hn hStar hL hR h1 ρ e s he hs hes hss hE hS hpolar heL
end
end ExpectationGap.FaithfulRetractionExpectation
#print axioms ExpectationGap.FaithfulRetractionExpectation.exists_normal_expectation
