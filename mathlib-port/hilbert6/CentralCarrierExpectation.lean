import CentralCarrierCornerLift
import CentralCarrierAssembly
import CentralSupportSOT

/-! # The central carrier of an expected corner is expected
All approximating maps are explicit finite double sums of corner expectations.
The limit on a possibly proper carrier acts on the concrete projection ranges. -/

noncomputable section
set_option maxHeartbeats 800000
set_option Elab.async false
open Filter Topology
open scoped BigOperators InnerProductSpace

namespace ExpectationGap.CarrierExpectation

open Candidate2AlgebraCorner Candidate2FiniteBranch Candidate2CentralCarrierAssembly
open Candidate2CentralCarrierGluing Candidate2CornerFixed
open CentralCarrierRow CentralCarrierFinitePrefix CarrierLift CentralSupport
open ConcreteVectorState Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
  (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (p : P.toStarSubalgebra) (hp : IsStarProjection p)

private theorem support_cuts {D : Type*} [CStarAlgebra D] {p : D}
    (r : Row p ι) (z : D) (hz : IsSelfAdjoint z) (h : ∀ i, z*r.v i = r.v i) (F : Finset ι) :
    z*q r F = q r F ∧ q r F*z = q r F := by
  have h' : z*q r F = q r F := by simp only [q, Finset.mul_sum, ← mul_assoc, h]
  exact ⟨h', by simpa only [star_mul, hz.star_eq, (q_projection r F).isSelfAdjoint.star_eq] using congrArg star h'⟩

private theorem support_finite {A D : Type*} [CStarAlgebra A] [CStarAlgebra D] {p : D}
    (r : Row p ι) (j : D →⋆ₐ[ℂ] A) (T : A →L[ℂ] D) (z : D) (F : Finset ι)
    (hl : z*q r F = q r F) (hr : q r F*z = q r F) (X : A) :
    z * finiteMap r j T F X * z = finiteMap r j T F X := by
  have h := prefix_compatible r j T (Finset.Subset.refl F) X
  calc
    _ = z * (q r F * finiteMap r j T F X * q r F) * z := congrArg (fun a => z * a * z) h.symm
    _ = (z*q r F) * finiteMap r j T F X * (q r F*z) := by simp only [mul_assoc]
    _ = _ := by rw [hl, hr, h]

private theorem projection_lift {A D : Type*} [CStarAlgebra A] [CStarAlgebra D]
    (v : D →⋆ₙₐ[ℂ] A) (hv : Function.Injective v) {b : D} {a : A} (h : v b = a)
    (ha : IsStarProjection a) : IsStarProjection b := by
  have hb : IsStarProjection (v b) := h ▸ ha
  refine ⟨?_, IsSelfAdjoint.of_map v hv hb.isSelfAdjoint⟩
  apply hv
  rw [map_mul, hb.isIdempotentElem.eq]

private theorem strong_cut (P : VonNeumannAlgebra K) (z : P.toStarSubalgebra) (hz : IsStarProjection z)
    (u : Finset ι → P.toStarSubalgebra)
    (hu : ∀ x, Tendsto (fun F => (u F).val x) atTop (𝓝 (z.val x)))
    (x : (definingProjection P z hz).space) :
    Tendsto (fun F => (compression P z hz (u F)).val x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun F => z.val ((u F).val x.val)) atTop (𝓝 x.val)
  have hx : z.val x.val = x.val := (definingProjection P z hz).apply_of_range x
  simpa only [hx, Function.comp_def] using (z.val.continuous.tendsto (z.val x.val)).comp (hu x.val)

private theorem transport_laws {A D U V : Type*} [CStarAlgebra A] [CStarAlgebra D]
    [CStarAlgebra U] [CStarAlgebra V] {p : D} (hp : IsSelfAdjoint p) (r : Row p ι)
    (j : D →⋆ₐ[ℂ] A) (T : A →L[ℂ] D) (u : U →⋆ₙₐ[ℂ] A) (v : V →⋆ₙₐ[ℂ] D)
    (hv : Function.Injective v) (k : V →⋆ₐ[ℂ] U) (hk : ∀ a, u (k a) = j (v a))
    (d : Finset ι → V) (f : Finset ι → U →L[ℂ] V)
    (hd : ∀ F, v (d F) = q r F) (hf : ∀ F X, v (f F X) = finiteMap r j T F (u X))
    (h : ∀ a, p*a*p=a → T (j a)=a ∧ (∀ X, T (j a*X)=a*T X) ∧ (∀ X, T (X*j a)=T X*a)) :
    (∀ F a, f F (k a) = d F * a * d F) ∧
    (∀ F G, F ⊆ G → ∀ X, d F * f G X * d F = f F X) ∧
    (∀ F G, F ⊆ G → ∀ a X, f G (k (d F*a*d F)*X) = (d F*a*d F)*f G X) ∧
    (∀ F G, F ⊆ G → ∀ a X, f G (X*k (d F*a*d F)) = f G X*(d F*a*d F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F a
    apply hv
    simp only [hf, hk, map_mul, hd]
    exact prefix_fix r j T hp (fun a ha => (h a ha).1) F (v a)
  · intro F G hFG X
    apply hv
    simp only [map_mul, hd, hf]
    exact prefix_compatible r j T hFG (u X)
  · intro F G hFG a X
    apply hv
    simp only [hf, map_mul u, hk, map_mul v, hd]
    have hb := cut_supported r hFG (v a)
    exact prefix_mul_left r j T hp (fun a ha => (h a ha).2.1) G _ hb.1 hb.2 (u X)
  · intro F G hFG a X
    apply hv
    simp only [hf, map_mul u, hk, map_mul v, hd]
    have hb := cut_supported r hFG (v a)
    exact prefix_mul_right r j T hp (fun a ha => (h a ha).2.2) G _ hb.1 hb.2 (u X)

private theorem norm_finite {U V : Type*} [CStarAlgebra U] [CStarAlgebra V]
    [PartialOrder U] [StarOrderedRing U] [PartialOrder V] [StarOrderedRing V]
    (k : V →⋆ₐ[ℂ] U) (d : V) (hd : IsStarProjection d) (f : U →L[ℂ] V)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hfix : ∀ a, f (k a) = d*a*d) : ‖f‖ ≤ 4 := by
  apply opNorm_le_four_of_positive_unit_bound f hf
  have h := hfix 1
  rw [map_one, mul_one, hd.isIdempotentElem.eq] at h
  rw [h]
  exact hd.norm_le

private theorem compressed_normal
    (A : VonNeumannAlgebra H) (B : VonNeumannAlgebra K)
    (a : A.toStarSubalgebra) (ha : IsStarProjection a)
    (b : B.toStarSubalgebra) (hb : IsStarProjection b)
    (f : A.toStarSubalgebra →L[ℂ] B.toStarSubalgebra) (hf : NormalMap A B f) :
    NormalMap (corner A a ha) (corner B b hb)
      ((compressL B b hb).comp (f.comp (extendL A a ha))) := by
  change NormalMap (corner A a ha) (corner B b hb)
    (compression B b hb ∘ (f ∘ embedding A a ha))
  exact (normal_compression B b hb).comp (hf.comp (show NormalMap (corner A a ha) A (embedding A a ha)
    from continuous_corner_embedding A a ha))

private theorem compressed_positive
    (A : VonNeumannAlgebra H) (B : VonNeumannAlgebra K)
    (a : A.toStarSubalgebra) (ha : IsStarProjection a)
    (b : B.toStarSubalgebra) (hb : IsStarProjection b)
    (f : A.toStarSubalgebra →L[ℂ] B.toStarSubalgebra) (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (X : (corner A a ha).toStarSubalgebra) (hX : 0 ≤ X) :
    0 ≤ (compressL B b hb).comp (f.comp (extendL A a ha)) X := by
  change 0 ≤ compression B b hb (f (embedding A a ha X))
  exact compression_nonneg B b hb (hf _ (map_nonneg (embedding A a ha) hX))

private theorem forget_cuts {A : Type*} {P Q R : A → Prop} (h : ∃ x, P x ∧ Q x ∧ R x) :
    ∃ x, P x ∧ Q x := h.elim (fun x hx => ⟨x,hx.1,hx.2.1⟩)


/-- Concrete finite maps on both projection ranges. -/
private def cutMap
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (F : Finset ι) :
    (corner M (j z) (hz.map j)).toStarSubalgebra →L[ℂ] (corner P z hz).toStarSubalgebra :=
  (compressL P z hz).comp ((finiteMap r j (upperLift M P j p hp E) F).comp (extendL M (j z) (hz.map j)))

private def cutQ {P : VonNeumannAlgebra K} {p : P.toStarSubalgebra} (r : Row p ι)
    (z : P.toStarSubalgebra) (hz : IsStarProjection z) (F : Finset ι) :
    (corner P z hz).toStarSubalgebra := compression P z hz (q r F)

private theorem embeds_cutQ {P : VonNeumannAlgebra K} {p : P.toStarSubalgebra}
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hsup : ∀ k, z * r.v k = r.v k) (F : Finset ι) :
    embedding P z hz (cutQ r z hz F) = q r F := by
  have hq := support_cuts r z hz.isSelfAdjoint hsup F
  exact (embedding_compression P z hz (q r F)).trans (by rw [hq.1, hq.2])

private theorem cutQ_projection {P : VonNeumannAlgebra K} {p : P.toStarSubalgebra}
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hsup : ∀ k, z * r.v k = r.v k)
    (F : Finset ι) : IsStarProjection (cutQ r z hz F) :=
  projection_lift (embedding P z hz) (embedding_injective P z hz) (embeds_cutQ r z hz hsup F) (q_projection r F)

private theorem embeds_cutMap
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hsup : ∀ k, z * r.v k = r.v k)
    (F : Finset ι) (X : (corner M (j z) (hz.map j)).toStarSubalgebra) :
    embedding P z hz (cutMap M P j p hp E r z hz F X) =
    finiteMap r j (upperLift M P j p hp E) F (embedding M (j z) (hz.map j) X) := by
  have hq := support_cuts r z hz.isSelfAdjoint hsup F
  exact (embedding_compression P z hz _).trans
    (support_finite r j (upperLift M P j p hp E) z F hq.1 hq.2 (embedding M (j z) (hz.map j) X))

private theorem cutMap_normal
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (hn : NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E)
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (F : Finset ι) :
    NormalMap (corner M (j z) (hz.map j)) (corner P z hz) (cutMap M P j p hp E r z hz F) :=
  compressed_normal M P (j z) (hz.map j) z hz (finiteMap r j (upperLift M P j p hp E) F)
    (finiteMap_normal M P j p r (upperLift M P j p hp E) (upperLift_normal M P j p hp E hn) F)

private theorem cutMap_positive
    (i : (corner P p hp).toStarSubalgebra →⋆ₐ[ℂ] (corner M (j p) (hp.map j)).toStarSubalgebra)
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (hE : IsExpectation i E)
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (F : Finset ι)
    (X : (corner M (j z) (hz.map j)).toStarSubalgebra) (hX : 0 ≤ X) :
    0 ≤ cutMap M P j p hp E r z hz F X :=
  compressed_positive M P (j z) (hz.map j) z hz (finiteMap r j (upperLift M P j p hp E) F)
    (finiteMap_nonneg M P j p hp r i E hE F) X hX

private def Laws {U V : Type*} [CStarAlgebra U] [CStarAlgebra V]
    (k : V →⋆ₐ[ℂ] U) (d : Finset ι → V) (f : Finset ι → U →L[ℂ] V) : Prop :=
  (∀ F a, f F (k a) = d F * a * d F) ∧
  (∀ F G, F ⊆ G → ∀ X, d F * f G X * d F = f F X) ∧
  (∀ F G, F ⊆ G → ∀ a X, f G (k (d F*a*d F)*X) = (d F*a*d F)*f G X) ∧
  (∀ F G, F ⊆ G → ∀ a X, f G (X*k (d F*a*d F)) = f G X*(d F*a*d F))

private theorem cutMap_laws
    (i : (corner P p hp).toStarSubalgebra →⋆ₐ[ℂ] (corner M (j p) (hp.map j)).toStarSubalgebra)
    (hi : ∀ a, embedding M (j p) (hp.map j) (i a) = j (embedding P p hp a))
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (hE : IsExpectation i E)
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z) (hsup : ∀ k, z * r.v k = r.v k)
    (iz : (corner P z hz).toStarSubalgebra →⋆ₐ[ℂ] (corner M (j z) (hz.map j)).toStarSubalgebra)
    (hiz : ∀ a, embedding M (j z) (hz.map j) (iz a) = j (embedding P z hz a)) :
    Laws iz (cutQ r z hz) (cutMap M P j p hp E r z hz) :=
  transport_laws (A := M.toStarSubalgebra) (D := P.toStarSubalgebra)
    (U := (corner M (j z) (hz.map j)).toStarSubalgebra) (V := (corner P z hz).toStarSubalgebra)
    hp.isSelfAdjoint r j (upperLift M P j p hp E) (embedding M (j z) (hz.map j))
    (embedding P z hz) (embedding_injective P z hz) iz hiz (cutQ r z hz) (cutMap M P j p hp E r z hz)
    (embeds_cutQ r z hz hsup) (embeds_cutMap M P j p hp E r z hz hsup) (upperLift_laws M P j p hp i hi E hE)

/-- Supply a uniform norm bound from positivity and finite retraction. -/
private theorem finish_from_laws
    (A : VonNeumannAlgebra H) (B : VonNeumannAlgebra K)
    (k : B.toStarSubalgebra →⋆ₐ[ℂ] A.toStarSubalgebra) (hk : NormalMap B A k)
    (d : Finset ι → B.toStarSubalgebra) (hd : ∀ F, IsStarProjection (d F))
    (hs : ∀ x, Tendsto (fun F => (d F).val x) atTop (𝓝 x))
    (f : Finset ι → A.toStarSubalgebra →L[ℂ] B.toStarSubalgebra)
    (hn : ∀ F, NormalMap A B (f F)) (hpos : ∀ F x, 0 ≤ x → 0 ≤ f F x)
    (hl : Laws k d f) :
    ∃ F : A.toStarSubalgebra →L[ℂ] B.toStarSubalgebra, IsExpectation k F ∧ NormalMap A B F :=
  forget_cuts (exists_normal_expectation_of_finite_cuts A B k hk d
    (fun F => (hd F).isSelfAdjoint) (fun F => (hd F).norm_le) hs f 4 (by norm_num)
    (fun F => norm_finite k (d F) (hd F) (f F) (hpos F) (hl.1 F))
    hn hpos hl.2.1 hl.1 hl.2.2.1 hl.2.2.2)

/-- A resolving row over the given corner supplies all the hypotheses of
normal gluing on the indicated proper summand. -/
theorem exists_on_resolving_cut
    (i : (corner P p hp).toStarSubalgebra →⋆ₐ[ℂ] (corner M (j p) (hp.map j)).toStarSubalgebra)
    (hi : ∀ a, embedding M (j p) (hp.map j) (i a) = j (embedding P p hp a))
    (E : (corner M (j p) (hp.map j)).toStarSubalgebra →L[ℂ] (corner P p hp).toStarSubalgebra)
    (hE : IsExpectation i E) (hn : NormalMap (corner M (j p) (hp.map j)) (corner P p hp) E)
    (r : Row p ι) (z : P.toStarSubalgebra) (hz : IsStarProjection z)
    (hsup : ∀ k, z * r.v k = r.v k)
    (hs : ∀ x, Tendsto (fun F : Finset ι => (q r F).val x) atTop (𝓝 (z.val x)))
    (iz : (corner P z hz).toStarSubalgebra →⋆ₐ[ℂ] (corner M (j z) (hz.map j)).toStarSubalgebra)
    (hiz : ∀ a, embedding M (j z) (hz.map j) (iz a) = j (embedding P z hz a))
    (hin : NormalMap (corner P z hz) (corner M (j z) (hz.map j)) iz) :
    ∃ F : (corner M (j z) (hz.map j)).toStarSubalgebra →L[ℂ] (corner P z hz).toStarSubalgebra,
      IsExpectation iz F ∧ NormalMap (corner M (j z) (hz.map j)) (corner P z hz) F :=
  finish_from_laws (corner M (j z) (hz.map j)) (corner P z hz) iz hin
    (cutQ r z hz) (cutQ_projection r z hz hsup) (strong_cut P z hz (q r) hs)
    (cutMap M P j p hp E r z hz) (cutMap_normal M P j p hp E hn r z hz)
    (cutMap_positive M P j p hp i E hE r z hz) (cutMap_laws M P j p hp i hi E hE r z hz hsup iz hiz)

end ExpectationGap.CarrierExpectation
#print axioms ExpectationGap.CarrierExpectation.exists_on_resolving_cut
