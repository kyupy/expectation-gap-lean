import CentralCarrierRowAlgebra
import FiniteBranchAssembly

/-! Lift a genuine expected corner to its actual finite row prefixes.
Both corner operations are concrete; the map from the upper algebra is
the corner expectation sandwiched between compression and zero extension. -/

noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Topology CStarAlgebra
namespace ExpectationGap.CarrierLift

open Candidate2AlgebraCorner Candidate2FiniteBranch CentralCarrierRow CentralCarrierFinitePrefix
open ConcreteVectorState UltraweakOperations Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Operations

variable (S : VonNeumannAlgebra H) (p : S.toStarSubalgebra) (hp : IsStarProjection p)

def extendL : (corner S p hp).toStarSubalgebra →L[ℂ] S.toStarSubalgebra :=
  let e := embedding S p hp
  let l : (corner S p hp).toStarSubalgebra →ₗ[ℂ] S.toStarSubalgebra :=
    { toFun := e, map_add' := map_add e, map_smul' := map_smul e }
  l.mkContinuous 1 fun x => by
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [norm_embedding, one_mul]

def compressL : S.toStarSubalgebra →L[ℂ] (corner S p hp).toStarSubalgebra :=
  let l : S.toStarSubalgebra →ₗ[ℂ] (corner S p hp).toStarSubalgebra :=
    { toFun := compression S p hp
      map_add' := fun x y => embedding_injective S p hp (by
        simp only [map_add, embedding_compression, mul_add, add_mul])
      map_smul' := fun c x => embedding_injective S p hp (by
        simp only [map_smul, embedding_compression, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]) }
  l.mkContinuous 1 fun x => by
    change ‖compression S p hp x‖ ≤ 1 * ‖x‖
    rw [← norm_embedding, embedding_compression, one_mul]
    calc
      _ ≤ ‖p * x‖ * ‖p‖ := norm_mul_le _ _
      _ ≤ ‖p * x‖ := mul_le_of_le_one_right (norm_nonneg _) hp.norm_le
      _ ≤ ‖p‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hp.norm_le

theorem compression_nonneg {X : S.toStarSubalgebra} (hX : 0 ≤ X) :
    0 ≤ compression S p hp X := by
  apply (NonUnitalStarAlgHom.map_le_map_iff (embedding S p hp) (embedding_injective S p hp)).mp
  rw [map_zero, embedding_compression]
  simpa only [hp.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hX p

end Operations

variable (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
  (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (p : P.toStarSubalgebra) (hp : IsStarProjection p)

local notation "Cp" => corner P p hp
local notation "Cm" => corner M (j p) (hp.map j)

def upperLift (E : (Cm).toStarSubalgebra →L[ℂ] (Cp).toStarSubalgebra) :
    M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra :=
  (extendL P p hp).comp (E.comp (compressL M (j p) (hp.map j)))

theorem upperLift_apply (E : (Cm).toStarSubalgebra →L[ℂ] (Cp).toStarSubalgebra)
    (X : M.toStarSubalgebra) :
    upperLift M P j p hp E X =
      embedding P p hp (E (compression M (j p) (hp.map j) X)) := rfl

theorem upperLift_normal (E : (Cm).toStarSubalgebra →L[ℂ] (Cp).toStarSubalgebra)
    (hn : NormalMap Cm Cp E) : NormalMap M P (upperLift M P j p hp E) :=
  (show NormalMap Cp P (embedding P p hp) from Candidate2CornerFixed.continuous_corner_embedding P p hp).comp
    (hn.comp (normal_compression M (j p) (hp.map j)))

theorem split_support {A : Type*} [Semigroup A] {e b : A} (he : e * e = e)
    (h : e * b * e = b) : e * b = b ∧ b * e = b := by
  constructor
  · calc
      _ = e * (e * b * e) := congrArg (e * ·) h.symm
      _ = b := by simpa only [← mul_assoc, he] using h
  · calc
      _ = (e * b * e) * e := congrArg (· * e) h.symm
      _ = b := by simpa only [mul_assoc, he] using h

private theorem algebra_laws {A D U V : Type*} [CStarAlgebra A] [CStarAlgebra D]
    [CStarAlgebra U] [CStarAlgebra V] (j : D →⋆ₐ[ℂ] A) (p : D) (hp : p*p=p)
    (u : U →⋆ₙₐ[ℂ] A) (hu : Function.Injective u) (v : V →⋆ₙₐ[ℂ] D)
    (c : A → U) (d : D → V) (hc : ∀ x, u (c x) = j p*x*j p) (hd : ∀ a, v (d a) = p*a*p)
    (i : V →⋆ₐ[ℂ] U) (hi : ∀ a, u (i a) = j (v a)) (E : U →L[ℂ] V)
    (hfix : ∀ a, E (i a) = a) (hL : ∀ a x, E (i a*x) = a*E x) (hR : ∀ a x, E (x*i a) = E x*a)
    (a : D) (ha : p*a*p=a) :
    v (E (c (j a))) = a ∧ (∀ X, v (E (c (j a * X))) = a * v (E (c X))) ∧
      (∀ X, v (E (c (X * j a))) = v (E (c X)) * a) := by
  let b := d a
  have hb : v b = a := (hd a).trans ha
  have hi' : u (i b) = j a := (hi b).trans (congrArg j hb)
  have he₀ : c (j a) = i b := by
    apply hu
    exact ((hc (j a)).trans (by simpa only [map_mul] using congrArg j ha)).trans hi'.symm
  obtain ⟨hl, hr⟩ := split_support hp ha
  have hl' : j p * j a = j a := (map_mul j p a).symm.trans (congrArg j hl)
  have hr' : j a * j p = j a := (map_mul j a p).symm.trans (congrArg j hr)
  refine ⟨by rw [he₀, hfix, hb], ?_, ?_⟩
  · intro X
    have he : c (j a * X) = i b * c X := by
      apply hu
      rw [map_mul, hc, hc, hi']
      simp only [← mul_assoc, hl', hr']
    rw [he, hL, map_mul, hb]
  · intro X
    have he : c (X * j a) = c X * i b := by
      apply hu
      rw [map_mul, hc, hc, hi']
      simp only [mul_assoc, hl', hr']
    rw [he, hR, map_mul, hb]

/-- Exact identities of the lifted map on its supported multipliers. -/
theorem upperLift_laws
    (i : (Cp).toStarSubalgebra →⋆ₐ[ℂ] (Cm).toStarSubalgebra)
    (hi : ∀ a, embedding M (j p) (hp.map j) (i a) = j (embedding P p hp a))
    (E : (Cm).toStarSubalgebra →L[ℂ] (Cp).toStarSubalgebra) (hE : IsExpectation i E)
    (a : P.toStarSubalgebra) (ha : p * a * p = a) :
    upperLift M P j p hp E (j a) = a ∧
    (∀ X, upperLift M P j p hp E (j a * X) = a * upperLift M P j p hp E X) ∧
    (∀ X, upperLift M P j p hp E (X * j a) = upperLift M P j p hp E X * a) := by
  exact algebra_laws j p hp.isIdempotentElem.eq
    (embedding M (j p) (hp.map j)) (embedding_injective M (j p) (hp.map j)) (embedding P p hp)
    (compression M (j p) (hp.map j)) (compression P p hp)
    (embedding_compression M (j p) (hp.map j)) (embedding_compression P p hp)
    i hi E hE.2.1 hE.2.2.1 hE.2.2.2 a ha

private theorem normal_sum {t : Finset ι}
    (f : ι → M.toStarSubalgebra → P.toStarSubalgebra) (hf : ∀ i, NormalMap M P (f i)) :
    NormalMap M P (fun X => ∑ i ∈ t, f i X) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact @continuous_const _ _ (ultraweakTopology M) (ultraweakTopology P) _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    let _ : TopologicalSpace (WOTCarrier M) := ultraweakTopology M
    exact continuous_ultraweak_add_of P (hf a) ih

theorem finiteMap_normal (r : Row p ι) (T : M.toStarSubalgebra →L[ℂ] P.toStarSubalgebra)
    (hT : NormalMap M P T) (F : Finset ι) : NormalMap M P (finiteMap r j T F) := by
  have hn (i k : ι) : NormalMap M P (fun X => r.v i * T (entry r j i k X) * star (r.v k)) := by
    have h₁ : NormalMap M M (fun X => j (star (r.v i)) * X) := continuous_ultraweak_mul_left M _
    have h₂ : NormalMap M M (fun X => X * j (r.v k)) := continuous_ultraweak_mul_right M _
    have h₃ : NormalMap P P (fun X => r.v i * X) := continuous_ultraweak_mul_left P _
    have h₄ : NormalMap P P (fun X => X * star (r.v k)) := continuous_ultraweak_mul_right P _
    exact h₄.comp (h₃.comp (hT.comp (h₂.comp h₁)))
  have hh := normal_sum M P (t := F) _ (fun i => normal_sum M P (t := F) _ (hn i))
  simpa only [NormalMap, prefix_apply] using hh

private theorem algebra_positive {A D U V : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [CStarAlgebra U] [PartialOrder U] [StarOrderedRing U]
    [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V] (j : D →⋆ₐ[ℂ] A) (p : D) (hp : IsSelfAdjoint p)
    (u : U →⋆ₙₐ[ℂ] A) (hu : Function.Injective u) (v : V →⋆ₙₐ[ℂ] D) (c : A → U)
    (hc : ∀ x, u (c x) = j p*x*j p) (T : A →L[ℂ] D) (Ec : U →CP V)
    (hT : ∀ x, T x = v (Ec (c x))) (r : Row p ι) (F : Finset ι) (X : A) (hX : 0 ≤ X) :
    0 ≤ finiteMap r j T F X := by
  classical
  let Y : CStarMatrix F F U := CStarMatrix.ofMatrix fun a b => c (entry r j a.val b.val X)
  have hY (a b : F) : u (Y a b) = star (j (r.v a.val)) * X * j (r.v b.val) := by
    change u (c (entry r j a.val b.val X)) = _
    have ha : p * star (r.v a.val) = star (r.v a.val) := by
      simpa only [star_mul, hp.star_eq] using congrArg star (r.right_support a.val)
    rw [hc, entry]
    calc
      _ = j (p * star (r.v a.val)) * X * j (r.v b.val * p) := by simp only [map_mul, mul_assoc]
      _ = _ := by rw [ha, r.right_support, map_star]
  have h := finite_cp_prefix_nonneg u hu v Ec (fun a : F => j (r.v a.val))
    (fun a : F => r.v a.val) X hX Y hY
  let t (a b : ι) := r.v a * v (Ec (c (entry r j a b X))) * star (r.v b)
  change 0 ≤ ∑ a : F, ∑ b : F, t a.val b.val at h
  have hinner (a : ι) : (∑ b : F, t a b.val) = ∑ b ∈ F, t a b := Finset.sum_coe_sort F (t a)
  have houter := Finset.sum_coe_sort F (fun a => ∑ b ∈ F, t a b)
  simp only [hinner, houter] at h
  simpa only [prefix_apply, hT] using h

theorem finiteMap_nonneg (r : Row p ι)
    (i : (Cp).toStarSubalgebra →⋆ₐ[ℂ] (Cm).toStarSubalgebra)
    (E : (Cm).toStarSubalgebra →L[ℂ] (Cp).toStarSubalgebra) (hE : IsExpectation i E)
    (F : Finset ι) (X : M.toStarSubalgebra) (hX : 0 ≤ X) :
    0 ≤ finiteMap r j (upperLift M P j p hp E) F X := by
  obtain ⟨Ec, he⟩ := hE.1
  have hT (x : M.toStarSubalgebra) : upperLift M P j p hp E x =
      embedding P p hp (Ec (compression M (j p) (hp.map j) x)) :=
    congrArg (embedding P p hp) (LinearMap.congr_fun he _).symm
  exact algebra_positive j p hp.isSelfAdjoint (embedding M (j p) (hp.map j))
    (embedding_injective M (j p) (hp.map j)) (embedding P p hp) (compression M (j p) (hp.map j))
    (embedding_compression M (j p) (hp.map j)) (upperLift M P j p hp E) Ec hT r F X hX

end ExpectationGap.CarrierLift

#print axioms ExpectationGap.CarrierLift.upperLift_laws
#print axioms ExpectationGap.CarrierLift.upperLift_normal
#print axioms ExpectationGap.CarrierLift.finiteMap_normal
#print axioms ExpectationGap.CarrierLift.finiteMap_nonneg
