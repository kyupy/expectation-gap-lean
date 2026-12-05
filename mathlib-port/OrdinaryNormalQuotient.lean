import OrdinaryMapExtension
import UltraweakOperations
import NormalizeNormalExpectation

/-!
# A normal quotient homomorphism from an ordinary enveloping representation

Extending the identity of the original concrete algebra gives the quotient
map. Uniqueness against bounded vector coefficients and separate ultraweak
continuity show that the extension is multiplicative and star preserving.
The central support description of its kernel is a separate step.
-/

noncomputable section
open scoped InnerProductSpace Topology

namespace ExpectationGap.OrdinaryNormalQuotient

open ConcreteVectorState ConcretePredualDuality OrdinaryScalarExtension OrdinaryMapExtension
open UltraweakOperations Candidate2Hermitian

variable {A : Type*} [CStarAlgebra A]
variable {H K J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

/-- A bounded map with the actual concrete ultraweak continuity. -/
def NormalMap (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (F : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra) : Prop :=
  Continuous[ultraweakTopology M, ultraweakTopology P]
    (fun Y : WOTCarrier M => normToWOT P (F (wotToNorm M Y)))

theorem NormalMap.comp {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra K}
    {Q : VonNeumannAlgebra J} {F : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra}
    {G : P.toStarSubalgebra →L[ℂ] Q.toStarSubalgebra}
    (hG : NormalMap P Q G) (hF : NormalMap M P F) : NormalMap M Q (G.comp F) :=
  @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) (ultraweakTopology Q)
    _ _ hG hF

private theorem normal_coefficient (P : VonNeumannAlgebra K) (x y : K) :
    NormalScalar P (coefficient P x y) := by
  have hc : Continuous (fun U : K →WOT[ℂ] K => ⟪y, U x⟫_ℂ) :=
    ContinuousLinearMapWOT.continuous_inner_apply continuous_id x y
  exact @Continuous.comp _ _ _ (ultraweakTopology P) inferInstance inferInstance
    (fun Z : WOTCarrier P => Z.val) _ hc (continuous_ultraweak_to_ambient_wot P)

theorem NormalMap.coefficient_comp {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra K}
    {F : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra} (hF : NormalMap M P F) (x y : K) :
    NormalScalar M ((coefficient P x y).comp F) :=
  @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P) inferInstance
    _ _ (normal_coefficient P x y) hF

/-- Two normal bounded maps agreeing on a represented WOT-dense unit ball
source agree everywhere. The argument is scalar uniqueness on all vector tests. -/
theorem normal_map_eq_of_agree (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (π : A →⋆ₐ[ℂ] M.toStarSubalgebra) (hπ : Function.Injective π) (hD : WOTBallDense M π)
    {F G : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra}
    (hF : NormalMap M P F) (hG : NormalMap M P G) (h : ∀ a : A, F (π a) = G (π a)) :
    F = G := by
  ext Y : 1
  apply Subtype.ext
  ext x
  apply ext_inner_left ℂ
  intro y
  let ψ := coefficient P x y
  let f := (ψ.comp F).comp (ExpectationGap.Statement.boundedInclusion π hπ)
  have eF : ExtendsScalar M π (ψ.comp F) f := fun _ => rfl
  have eG : ExtendsScalar M π (ψ.comp G) f := by
    intro a
    change ψ (G (π a)) = ψ (F (π a))
    rw [h a]
  have heq := normal_extension_unique M π hπ hD f (hF.coefficient_comp x y)
    (hG.coefficient_comp x y) eF eG
  exact DFunLike.congr_fun heq Y

omit [CStarAlgebra A] in
private theorem normal_leftMul (M : VonNeumannAlgebra H) (x : M.toStarSubalgebra) :
    NormalMap M M (ContinuousLinearMap.mul ℂ M.toStarSubalgebra x) :=
  continuous_ultraweak_mul_left M x

omit [CStarAlgebra A] in
private theorem normal_rightMul (M : VonNeumannAlgebra H) (x : M.toStarSubalgebra) :
    NormalMap M M ((ContinuousLinearMap.mul ℂ M.toStarSubalgebra).flip x) :=
  continuous_ultraweak_mul_right M x

theorem NormalMap.starConjugate {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra K}
    {F : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra} (hF : NormalMap M P F) :
    NormalMap M P (starConjugate F) := by
  let g (T : WOTCarrier M) := normToWOT P (F (wotToNorm M T))
  have h₁ := @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology M)
    (ultraweakTopology P) (starWOT M) g hF (continuous_ultraweak_star M)
  exact @Continuous.comp _ _ _ (ultraweakTopology M) (ultraweakTopology P)
    (ultraweakTopology P) (g ∘ starWOT M) (starWOT P) (continuous_ultraweak_star P) h₁

set_option maxHeartbeats 850000 in
/-- The ordinary scalar/map extension of the identity on a concrete original
algebra is a normal surjective unital star homomorphism from its enveloping
representation. No assertion about the kernel's central projection is used. -/
theorem exists_normal_star_quotient (R : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (π : P.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra)
    (hπ : Function.Injective π) (hD : WOTBallDense R π) (hStates : RealizesStates R π) :
    ∃ ρ : R.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra,
      (∀ x, ρ (π x) = x) ∧ Function.Surjective ρ ∧
      Continuous[ultraweakTopology R, ultraweakTopology P]
        (fun T : WOTCarrier R => normToWOT P (ρ (wotToNorm R T))) := by
  obtain ⟨F, hFE₀, -, hFN⟩ := exists_normal_map_extension R P π hπ hD hStates
    (ContinuousLinearMap.id ℂ P.toStarSubalgebra)
  have hFE (x : P.toStarSubalgebra) : F (π x) = x := hFE₀ x
  have hF : NormalMap R P F := hFN
  have hOne : F 1 = 1 := by simpa only [map_one] using hFE (1 : P.toStarSubalgebra)
  have hStarConj : starConjugate F = F := by
    refine normal_map_eq_of_agree R P π hπ hD hF.starConjugate hF (fun x => ?_)
    rw [starConjugate_apply, ← map_star π x, hFE, star_star, hFE]
  have hStar (a : R.toStarSubalgebra) : F (star a) = star (F a) := by
    have he := DFunLike.congr_fun hStarConj (star a)
    simpa only [starConjugate_apply, star_star] using he.symm
  have hMulRep (x : P.toStarSubalgebra) (Y : R.toStarSubalgebra) :
      F (π x * Y) = F (π x) * F Y := by
    let L := F.comp (ContinuousLinearMap.mul ℂ R.toStarSubalgebra (π x))
    let G := (ContinuousLinearMap.mul ℂ P.toStarSubalgebra (F (π x))).comp F
    have hL : NormalMap R P L := hF.comp (normal_leftMul R (π x))
    have hG : NormalMap R P G := (normal_leftMul P (F (π x))).comp hF
    have hEq := normal_map_eq_of_agree R P π hπ hD hL hG (fun y => by
      change F (π x * π y) = F (π x) * F (π y)
      rw [← map_mul π x y, hFE, hFE, hFE])
    exact DFunLike.congr_fun hEq Y
  have hMul (X Y : R.toStarSubalgebra) : F (X * Y) = F X * F Y := by
    let L := F.comp ((ContinuousLinearMap.mul ℂ R.toStarSubalgebra).flip Y)
    let G := ((ContinuousLinearMap.mul ℂ P.toStarSubalgebra).flip (F Y)).comp F
    have hL : NormalMap R P L := hF.comp (normal_rightMul R Y)
    have hG : NormalMap R P G := (normal_rightMul P (F Y)).comp hF
    have hEq := normal_map_eq_of_agree R P π hπ hD hL hG (fun x => hMulRep x Y)
    exact DFunLike.congr_fun hEq X
  let ρ : R.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra :=
    { toFun := F
      map_one' := hOne
      map_mul' := hMul
      map_zero' := map_zero F
      map_add' := map_add F
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, hOne]
      map_star' := hStar }
  exact ⟨ρ, hFE, fun x => ⟨π x, hFE x⟩, hFN⟩

end ExpectationGap.OrdinaryNormalQuotient
