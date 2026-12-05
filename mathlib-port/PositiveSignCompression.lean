import FiniteBranchAssembly
import ConcreteNormalJordan
import SignedBimoduleCentralCap

/-! A normal Hermitian unital bimodule map onto a range with a faithful normal
functional yields a normal expectation. Compression by e+s uses its positive
scalar sign; there is no globally chosen family of compatible signs. -/
open Set ContinuousLinearMap
open scoped ComplexOrder Topology
namespace ExpectationGap.PositiveSignCompression
open Candidate2FiniteBranch ConcreteVectorState Candidate2ConcreteNormalJordan
open SignedBimoduleCentralCap TwoSidedUniversalAverage
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem exists_normal_expectation (P : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (φ : P.toStarSubalgebra →P[ℂ] ℂ)
    (hfφ : ∀ x, 0 ≤ x → φ x=0 → x=0)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (S : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hn : NormalMap N P S)
    (hStar : ∀ x, S (star x)=star (S x)) (hL : ∀ p x, S (j p*x)=p*S x)
    (hR : ∀ x p, S (x*j p)=S x*p) (h1 : S 1=1)
    (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (e s : N.toStarSubalgebra)
      (he : IsStarProjection e) (hs : IsSelfAdjoint s) (hes : e*s=s) (hss : s*s=e)
      (hE : ∀ p, Commute e (j p)) (hS : ∀ p, Commute s (j p))
      (hpolar : ∀ x, φ (S x)=ρ (s*x)) (heL : ∀ x, ρ (e*x)=ρ x) :
    ∃ E : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra,
      Statement.IsExpectation j E ∧ NormalMap N P E := by
  let d := e+s
  have hse : s*e=s := by simpa only [star_mul,he.isSelfAdjoint.star_eq,hs.star_eq] using congrArg star hes
  have hsd : IsSelfAdjoint d := he.isSelfAdjoint.add hs
  have hsc (p) : Commute d (j p) := (hE p).add_left (hS p)
  have hds : s*d=d := by change s*(e+s)=e+s; rw [mul_add,hse,hss,add_comm]
  have hdd : d*d=d+d := by
    dsimp only [d]; rw [add_mul,mul_add,mul_add,he.isIdempotentElem.eq,hes,hse,hss]; abel
  let T := compress S d
  have hl : LeftModuleMap j T := compress_left hL hsc
  have hr : RightModuleMap j T := compress_right hR hsc
  have ht x : T (star x)=star (T x) := compress_map_star hStar hsd x
  have hscal (x) : φ (T x)=ρ (d*x*d) := by
    change φ (S (d*x*d))=_
    rw [hpolar,← mul_assoc,← mul_assoc,hds]
  let θ : Unit → P.toStarSubalgebra →ₚ[ℂ] ℂ := fun _ => φ.toPositiveLinearMap
  have hθ : JointlyFaithful θ := fun a ha hh => hfφ a ha (hh ())
  have hpos : ∀ x, 0≤x → 0≤T x := by
    apply positive_of_scalarSlices θ hθ hl hr ht
    intro i x hx
    change 0≤φ (T x)
    rw [hscal]
    exact ρ.map_nonneg (by simpa only [hsd.star_eq] using star_left_conjugate_nonneg hx d)
  have hfix (b : P.toStarSubalgebra) : S (j b)=b := by
    simpa only [mul_one,h1] using hL b 1
  have hflo : 1 ≤ T 1 := by
    apply sub_nonneg.mp
    apply nonneg_of_faithful_cutdowns θ hθ ((IsSelfAdjoint.of_nonneg (hpos 1 zero_le_one)).sub
      (show IsSelfAdjoint (1 : P.toStarSubalgebra) from star_one _))
    intro _ b
    let y := star b*b
    have hy : 0≤y := star_mul_self_nonneg b
    have htest : star b*T 1*b=T (j y) := by
      rw [← hl, ← hr]
      simp [y]
    have hval : φ (T (j y)) = (ρ (j y)+φ y)+(ρ (j y)+φ y) := by
      rw [hscal, mul_assoc, ← (hsc y).eq, ← mul_assoc, hdd,add_mul,map_add]
      have heq : ρ (d*j y)=ρ (j y)+φ y := by
        change ρ ((e+s)*j y)=_
        rw [add_mul,map_add,heL,← hpolar,hfix]
      rw [heq]
    change 0 ≤ φ (star b*(T 1-1)*b)
    rw [mul_sub,sub_mul,mul_one,htest,map_sub,sub_nonneg,hval]
    have h0 := ρ.map_nonneg (map_nonneg j hy)
    have h₀ := φ.map_nonneg hy
    exact (le_add_of_nonneg_left h0).trans (le_add_of_nonneg_right (add_nonneg h0 h₀))
  have hnT : NormalMap N P T := by
    let k : N.toStarSubalgebra → N.toStarSubalgebra := fun x => d*x*d
    have hSand : NormalMap N N k :=
      (show NormalMap N N (fun x => x*d) from UltraweakOperations.continuous_ultraweak_mul_right N d).comp
        (show NormalMap N N (fun x => d*x) from UltraweakOperations.continuous_ultraweak_mul_left N d)
    exact hn.comp hSand
  apply Candidate2Normalize.exists_ultraweak_expectation_of_positive_floor N P j T hpos hl
    (fun p x => hr x p) hnT (c := 1) zero_lt_one
  simpa only [map_one] using hflo
end
end ExpectationGap.PositiveSignCompression
#print axioms ExpectationGap.PositiveSignCompression.exists_normal_expectation
