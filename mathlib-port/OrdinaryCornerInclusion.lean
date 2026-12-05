import OrdinaryLiftedDefect

/-!
# Concrete inclusion and restriction for the ordinary central corner

For an injective normal unital star homomorphism `i : R → M`, the
actual corners are included by extending an operator from the range
of `e`, applying `i`, and compressing to the range of `i(e)`. This
uses only centrality in `R` when proving commutation with represented
original elements; centrality in the larger algebra is not required.

Restriction of a lifted tester need not be unital. The full complex
defect has the ordinary operator-norm comparison when available. The
separate effect-floor statement uses no complex defect bound.
-/

noncomputable section
open scoped Topology CStarAlgebra

namespace ExpectationGap.OrdinaryCornerInclusion

open ConcreteVectorState OrdinaryLiftedDefect Candidate2AlgebraCorner Candidate2FiniteBranch
open Candidate2CornerFixed Candidate2Hermitian
open ExpectationGap.Statement

attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H J K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (M : VonNeumannAlgebra H) (R : VonNeumannAlgebra J)
  (i : R.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)
  (e : R.toStarSubalgebra) (he : IsStarProjection e)

/-- The unital star embedding from `eRe` into the actual `i(e)Mi(e)` corner. -/
def cornerInclusion :
    (corner R e he).toStarSubalgebra →⋆ₐ[ℂ] (corner M (i e) (he.map i)).toStarSubalgebra :=
  supportedHomIntoCorner M (i e) (he.map i)
    (i.toNonUnitalStarAlgHom.comp (embedding R e he)) (by
      change i (embedding R e he 1) = i e
      rw [embedding_unit])

@[simp] theorem embedding_cornerInclusion (a : (corner R e he).toStarSubalgebra) :
    embedding M (i e) (he.map i) (cornerInclusion M R i e he a) = i (embedding R e he a) :=
  embedding_supportedHom _ _ _ _ _ _

theorem cornerInclusion_injective (hi : Function.Injective i) :
    Function.Injective (cornerInclusion M R i e he) :=
  supportedHom_injective _ _ _ _ _ (hi.comp (embedding_injective R e he))

theorem cornerInclusion_normal (hin : NormalMap R M i) :
    NormalMap (corner R e he) (corner M (i e) (he.map i)) (cornerInclusion M R i e he) := by
  have hE : NormalMap (corner R e he) R (embedding R e he) := continuous_corner_embedding R e he
  exact (normal_compression M (i e) (he.map i)).comp (hin.comp hE)

/-- Taking the corner commutes with the original inclusion, even before
using the quotient agreement. -/
theorem cornerInclusion_compression (x : R.toStarSubalgebra) :
    cornerInclusion M R i e he (compression R e he x) = compression M (i e) (he.map i) (i x) := by
  apply embedding_injective M (i e) (he.map i)
  calc
    _ = i (embedding R e he (compression R e he x)) :=
      embedding_cornerInclusion M R i e he (compression R e he x)
    _ = i (e * x * e) := congrArg i (embedding_compression R e he x)
    _ = i e * i x * i e := by simp only [map_mul]
    _ = _ := (embedding_compression M (i e) (he.map i) (i x)).symm

variable {A : Type*} [CStarAlgebra A]

set_option maxHeartbeats 900000 in
/-- Exact agreement required when pulling a corner expectation back to
the original inclusion. -/
theorem cornerInclusion_agreement (P : VonNeumannAlgebra K)
    (πA : A →⋆ₐ[ℂ] M.toStarSubalgebra) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A)
    (πP : P.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra)
    (hag : ∀ p, i (πP p) = πA (j p))
    (ρ : R.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra) (hr : ∀ p, ρ (πP p) = p)
    (hρe : ρ e = 1) (k : (corner R e he).toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
    (hk : ∀ x, k x = ρ (embedding R e he x)) (p : P.toStarSubalgebra) :
    cornerInclusion M R i e he (k.symm p) = compression M (i e) (he.map i) (πA (j p)) := by
  have hval : k (compression R e he (πP p)) = p := calc
    _ = ρ (embedding R e he (compression R e he (πP p))) := hk _
    _ = ρ (e * πP p * e) := congrArg ρ (embedding_compression R e he (πP p))
    _ = _ := by simp only [map_mul, hρe, hr, one_mul, mul_one]
  have hident : k.symm p = compression R e he (πP p) :=
    (congrArg k.symm hval.symm).trans (k.symm_apply_apply _)
  calc
    _ = cornerInclusion M R i e he (compression R e he (πP p)) := congrArg _ hident
    _ = compression M (i e) (he.map i) (i (πP p)) := cornerInclusion_compression M R i e he (πP p)
    _ = _ := congrArg (compression M (i e) (he.map i)) (hag p)

/-- The ambient projection commutes with the *represented original
subalgebra*. No ambient centrality assumption has been used. -/
theorem imageProjection_commutes (P : VonNeumannAlgebra K)
    (πA : A →⋆ₐ[ℂ] M.toStarSubalgebra) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A)
    (πP : P.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra)
    (hag : ∀ p, i (πP p) = πA (j p)) (hc : ∀ a, Commute e a) (p : P.toStarSubalgebra) :
    Commute (i e) (πA (j p)) := by
  rw [← hag]
  exact (hc (πP p)).map i

/-- Norm-level extension from a concrete corner to its ambient algebra. -/
def boundedEmbedding (N : VonNeumannAlgebra H) (q : N.toStarSubalgebra) (hq : IsStarProjection q) :
    (corner N q hq).toStarSubalgebra →L[ℂ] N.toStarSubalgebra :=
  ({ toFun := embedding N q hq
     map_add' := map_add _
     map_smul' := map_smul _ } :
    (corner N q hq).toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra).mkContinuous 1 fun x => by
      change ‖embedding N q hq x‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_embedding]

@[simp] theorem boundedEmbedding_apply (N : VonNeumannAlgebra H) (q : N.toStarSubalgebra)
    (hq : IsStarProjection q) (a : (corner N q hq).toStarSubalgebra) :
    boundedEmbedding N q hq a = embedding N q hq a := rfl

/-- After restriction to the ambient corner, the actual complex operator
defect is no larger than the full lifted comparison with compression.
This is only asserted when there is such an operator-norm estimate. -/
theorem opDefect_restriction_le (hi : Function.Injective i)
    (V : M.toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra) :
    opDefect (cornerInclusion M R i e he) (cornerInclusion_injective M R i e he hi)
      (V.comp (boundedEmbedding M (i e) (he.map i))) ≤
        ‖V.comp (boundedInclusion i hi) - boundedCompression R e he‖ := by
  let D := V.comp (boundedInclusion i hi) - boundedCompression R e he
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg D)
  intro x hx
  change ‖V (embedding M (i e) (he.map i) (cornerInclusion M R i e he x)) - x‖ ≤ ‖D‖
  rw [embedding_cornerInclusion]
  have hh := D.le_opNorm (embedding R e he x)
  change ‖V (i (embedding R e he x)) - compression R e he (embedding R e he x)‖ ≤
    ‖D‖ * ‖embedding R e he x‖ at hh
  simpa only [compression_embedding, norm_embedding, hx, mul_one] using hh

/-- Restrict the actual Hermitian part to the ambient corner. It is a
normal star-preserving bounded tester satisfying exactly the same effect
floor; the conclusion does not claim it preserves the corner unit. -/
theorem exists_normal_restricted_tester_of_floor
    (V : M.toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra)
    (hVN : NormalMap M (corner R e he) V) {δ : ℝ}
    (hfloor : ∀ a : (corner R e he).toStarSubalgebra, 0 ≤ a → a ≤ 1 →
      a - algebraMap ℝ (corner R e he).toStarSubalgebra δ ≤
        hermitianPart V (i (embedding R e he a))) :
    ∃ W : (corner M (i e) (he.map i)).toStarSubalgebra →L[ℂ] (corner R e he).toStarSubalgebra,
      NormalMap (corner M (i e) (he.map i)) (corner R e he) W ∧
      (∀ x, W (star x) = star (W x)) ∧
      (∀ a : (corner R e he).toStarSubalgebra, 0 ≤ a → a ≤ 1 →
        a - algebraMap ℝ (corner R e he).toStarSubalgebra δ ≤ W (cornerInclusion M R i e he a)) := by
  let q := i e
  let hq := he.map i
  let W := (hermitianPart V).comp (boundedEmbedding M q hq)
  have hVN' : NormalMap M (corner R e he) (hermitianPart V) :=
    UltraweakOperations.continuous_ultraweak_hermitianPart M (corner R e he) V hVN
  have hEN : NormalMap (corner M q hq) M (embedding M q hq) := continuous_corner_embedding M q hq
  refine ⟨W, hVN'.comp hEN, ?_, ?_⟩
  · intro x
    change hermitianPart V (embedding M q hq (star x)) = star (hermitianPart V (embedding M q hq x))
    rw [map_star, hermitianPart_map_star]
  · intro a ha0 ha1
    change _ ≤ hermitianPart V (embedding M (i e) (he.map i) (cornerInclusion M R i e he a))
    rw [embedding_cornerInclusion]
    exact hfloor a ha0 ha1

end ExpectationGap.OrdinaryCornerInclusion
