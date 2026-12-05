import RelativePolarSupport
import JordanSupportedPolar
import FiniteBranchAssembly

/-! Actual commuting Jordan sign after forming the concrete support corner. -/
open Set ContinuousLinearMap
open scoped ComplexOrder CStarAlgebra
open Hilbert6.Modular
namespace ExpectationGap.RelativeJordanCommutation
open Candidate2FiniteBranch Candidate2AlgebraCorner Candidate2FinitePullback
open Candidate2ConcreteNormalJordan ConcreteVectorState
open RelativeSignCommutation FaithfulPolarSign RelativePolarSupport
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A compression of j into a reducing support is a unital homomorphism
to that corner, even when j need not be faithful on the corner. -/
private def cutHom (P : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (e : N.toStarSubalgebra) (he : IsStarProjection e) (hc : ∀ p, Commute e (j p)) :
    P.toStarSubalgebra →⋆ₐ[ℂ] (corner N e he).toStarSubalgebra := by
  let l : P.toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra :=
    { toFun := fun x => e*j x
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add]
      map_mul' := fun x y => by
        rw [map_mul, ← mul_assoc (e*j x) e (j y), mul_assoc e (j x) e, ← (hc x).eq,
          ← mul_assoc e e, he.isIdempotentElem.eq, mul_assoc]
      map_smul' := fun t x => by simp
      map_star' := fun x => by rw [map_star,star_mul,he.isSelfAdjoint.star_eq,← map_star j, (hc _).eq] }
  exact supportedHomIntoCorner N e he l (by change e*j 1=e; rw [map_one,mul_one])

private theorem cutHom_apply (P : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (e : N.toStarSubalgebra) (he : IsStarProjection e) (hc : ∀ p, Commute e (j p)) (p) :
    embedding N e he (cutHom P N j e he hc p)=e*j p := by
  unfold cutHom
  exact embedding_supportedHom _ _ _ _ _ _

theorem exists_commuting_polar (P : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (φ : P.toStarSubalgebra →P[ℂ] ℂ) (hnφ : IsUltraweak P φ)
    (hfφ : ∀ x, 0 ≤ x → φ x=0 → x=0)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (S : N.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) (hn : NormalMap N P S)
    (hStar : ∀ x, S (star x)=star (S x)) (hL : ∀ p x, S (j p*x)=p*S x)
    (hR : ∀ x p, S (x*j p)=S x*p)
    (hF : φ.toContinuousLinearMap.comp S ≠ 0) :
    ∃ (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (e s : N.toStarSubalgebra),
      IsStarProjection e ∧ IsSelfAdjoint s ∧ e*s=s ∧ s*s=e ∧
      (∀ p, Commute e (j p)) ∧ (∀ p, Commute s (j p)) ∧
      (∀ x, φ (S x)=ρ (s*x)) ∧ (∀ x, ρ (s*x)=ρ (x*s)) ∧
      (∀ x, ρ (e*x)=ρ x) ∧ IsUltraweak N ρ ∧ (ρ 1).re = ‖φ.toContinuousLinearMap.comp S‖ := by
  let f := φ.toContinuousLinearMap.comp S
  have hfn : IsUltraweak N f :=
    @Continuous.comp _ _ _ (ultraweakTopology N) (ultraweakTopology P) inferInstance _ _ hnφ hn
  have hfs x : f (star x) = star (f x) := by change φ (S (star x))=_; rw [hStar,map_star]; rfl
  obtain ⟨p,m,e,s,he,hpn,hmn,hsplit,hmass,_,hnul,hs,hes,hsq,hpolar,hcenter,hSupp,hfaith,hfa⟩ :=
    JordanSupportedPolar.exists_supported_polar N f hF hfs hfn
  let ρ := (p+m).toPositiveLinearMap
  have hρn : IsUltraweak N ρ := by
    let _ : TopologicalSpace (WOTCarrier N) := ultraweakTopology N
    exact hpn.add hmn
  obtain ⟨hP,hΩ⟩ := standard_range P φ.toPositiveLinearMap hnφ
    (fun a h => star_mul_self_eq_zero.mp (hfφ _ (star_mul_self_nonneg a) h))
  have hE := support_commutes φ hfφ hP hΩ ρ e s he hs hes hsq hnul hSupp hfaith j S hStar hL hR hpolar
  let A := corner N e he
  let i := embedding N e he
  let j' := cutHom P N j e he hE
  have hj' (x) : i (j' x)=e*j x := cutHom_apply P N j e he hE x
  have hiL (x) : e * i x=i x := by
    have h := (map_mul i 1 x).symm
    rw [one_mul,show i 1=e from embedding_unit N e he] at h
    exact h
  have hiR (x) : i x * e=i x := by
    have h := (map_mul i x 1).symm
    rw [mul_one,show i 1=e from embedding_unit N e he] at h
    exact h
  let iL : A.toStarSubalgebra →L[ℂ] N.toStarSubalgebra :=
    (LinearMap.ofClass i).mkContinuous 1 (fun x => by rw [one_mul]; exact (norm_embedding N e he x).le)
  let S' := S.comp iL
  let s' := compression N e he s
  have hse : s*e=s := by simpa only [star_mul, hs.star_eq,he.isSelfAdjoint.star_eq] using congrArg star hes
  have hsi : i s'=s := (embedding_compression N e he s).trans (by rw [hes,hse])
  have hs'2 : s'*s'=1 := embedding_injective N e he (by
    change i (s'*s')=i 1; rw [map_mul,hsi,hsq,embedding_unit])
  have hs'S : IsSelfAdjoint s' := by
    apply embedding_injective N e he
    change i (star s')=i s'
    rw [map_star,hsi,hs.star_eq]
  let ω := restrictCorner N e he ρ
  have hωn : IsUltraweak A ω :=
    @Continuous.comp _ _ _ (ultraweakTopology A) (ultraweakTopology N) inferInstance _ _
      hρn (Candidate2CornerFixed.continuous_corner_embedding N e he)
  have hSC : ∀ x, Commute s' (j' x) := by
    apply commutes_of_faithful_normal_polar P A φ hnφ hfφ ω hωn hfa j' S' s' hs'2 hs'S
    · intro x; change S (i (star x))=_; rw [map_star,hStar]; rfl
    · intro a x
      change S (i (j' a * x)) = a*S (i x)
      rw [map_mul,hj', (hE a).eq,mul_assoc,hiL,hL]
    · intro x a
      change S (i (x * j' a)) = S (i x)*a
      rw [map_mul,hj',← mul_assoc,hiR,hR]
    · intro x
      change f (i x)=ρ (i (s'*x))
      rw [map_mul,hsi]
      exact hpolar _
  have hSign (x) : Commute s (j x) := by
    have h := congrArg i (hSC x).eq
    rw [map_mul,map_mul,hsi,hj',← mul_assoc,hse,(hE x).eq,mul_assoc,hes] at h
    exact h
  refine ⟨ρ,e,s,he,hs,hes,hsq,hE,hSign,hpolar,hcenter,?_,hρn,?_⟩
  · intro x
    have h := (ExpectationGapCompression.null_effect_mul ρ (sub_nonneg.mpr he.le_one)
      (sub_le_self 1 he.nonneg) hnul).1 x
    rw [sub_mul,one_mul,map_sub,sub_eq_zero] at h
    exact h.symm
  · exact hmass
end
end ExpectationGap.RelativeJordanCommutation
#print axioms ExpectationGap.RelativeJordanCommutation.exists_commuting_polar
