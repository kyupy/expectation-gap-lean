import BimoduleCompletePositivity
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-! Positivity of the finite entrywise-amplified compression and synthesis.
The corner embeddings are genuinely nonunital, so reflect positivity
through the actual nonunital star matrix homomorphism. -/

noncomputable section
open scoped BigOperators CStarAlgebra
namespace ExpectationGap.CentralCarrierFinitePrefix

variable {A B C D : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev matrixMap (e : B →⋆ₙₐ[ℂ] A) :
    CStarMatrix ι ι B →⋆ₙₐ[ℂ] CStarMatrix ι ι A :=
  CStarMatrix.mapₙₐ e

theorem compressEntries_nonneg (e : B →⋆ₙₐ[ℂ] A) (he : Function.Injective e)
    (v : ι → A) (x : A) (hx : 0 ≤ x)
    (Y : CStarMatrix ι ι B) (hY : ∀ i j, e (Y i j) = star (v i) * x * v j) :
    0 ≤ Y := by
  classical
  have hm (X : CStarMatrix ι ι B) : matrixMap e X = X.map e := rfl
  apply (NonUnitalStarAlgHom.map_le_map_iff (matrixMap (ι := ι) e)
    (fun _ _ h => CStarMatrix.map_injective he h)).mp
  rw [map_zero, hm]
  cases isEmpty_or_nonempty ι with
  | inl he' =>
    have hz : Y.map e = 0 := CStarMatrix.ext fun i _ => isEmptyElim i
    rw [hz]
  | inr hi =>
    let k := Classical.choice hi
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    let Z : CStarMatrix ι ι A := CStarMatrix.ofMatrix fun i j => if i = k then y * v j else 0
    have hz : Y.map e = star Z * Z := by
      ext i j
      rw [CStarMatrix.map_apply, hY, CStarMatrix.mul_apply]
      simp only [CStarMatrix.star_apply]
      change star (v i) * (star y * y) * v j =
        ∑ a, star (if a = k then y * v i else 0) * (if a = k then y * v j else 0)
      have hpoint (a : ι) :
          star (if a = k then y * v i else 0) * (if a = k then y * v j else 0) =
            if a = k then star (y * v i) * (y * v j) else 0 := by
        split <;> simp_all
      simp_rw [hpoint]
      simp [star_mul, mul_assoc]
    rw [hz]
    exact star_mul_self_nonneg _

theorem synthesis_nonneg (e : C →⋆ₙₐ[ℂ] D) (v : ι → D)
    {Y : CStarMatrix ι ι C} (hY : 0 ≤ Y) :
    0 ≤ ∑ i, ∑ j, v i * e (Y i j) * star (v j) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr hi =>
    let k := Classical.choice hi
    let W : CStarMatrix ι ι D := CStarMatrix.ofMatrix fun i j => if j = k then star (v i) else 0
    have hY' : 0 ≤ matrixMap (ι := ι) e Y := map_nonneg _ hY
    have hdiag := Candidate2BimoduleCP.diagonal_nonneg_of_nonneg
      (star_left_conjugate_nonneg hY' W) k
    convert hdiag using 1
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_mul, mul_assoc]
    change (∑ i, ∑ j, v i * (e (Y i j) * star (v j))) =
      ∑ j, ∑ i, star (if k = k then star (v i) else 0) *
        (e (Y i j) * (if k = k then star (v j) else 0))
    simpa only [ite_true, star_star] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j => v i * (e (Y i j) * star (v j))))

/-- Apply the actual CP map entrywise between the finite compression and
synthesis; no bounded operator on an infinite matrix space is used. -/
theorem finite_cp_prefix_nonneg
    (aIn : B →⋆ₙₐ[ℂ] A) (haIn : Function.Injective aIn) (bOut : C →⋆ₙₐ[ℂ] D)
    (E : B →CP C) (u : ι → A) (v : ι → D)
    (X : A) (hX : 0 ≤ X) (Y : CStarMatrix ι ι B)
    (hY : ∀ i j, aIn (Y i j) = star (u i) * X * u j) :
    0 ≤ ∑ i, ∑ j, v i * bOut (E (Y i j)) * star (v j) := by
  have hcomp := compressEntries_nonneg aIn haIn u X hX Y hY
  have hmap : 0 ≤ Y.map E := CompletelyPositiveMap.map_cstarMatrix_nonneg E Y hcomp
  exact synthesis_nonneg bOut v hmap


/-- A uniform bound, sufficient for arbitrary directed finite prefixes.
No Russo--Dye argument is needed. -/
theorem opNorm_le_four_of_positive_unit_bound (F : A →L[ℂ] D)
    (hpos : ∀ x : A, 0 ≤ x → 0 ≤ F x) (hunit : ‖F 1‖ ≤ 1) : ‖F‖ ≤ 4 := by
  have hmono : Monotone F := by
    intro a b hab
    have hz := hpos (b - a) (sub_nonneg.mpr hab)
    rw [map_sub, sub_nonneg] at hz
    exact hz
  refine F.opNorm_le_bound (by norm_num) fun x => ?_
  obtain ⟨v, hv, hvn, hx⟩ := CStarAlgebra.exists_sum_four_nonneg x
  have hout (i : Fin 4) : ‖F (v i)‖ ≤ ‖x‖ := by
    have hbound : v i ≤ algebraMap ℝ A ‖x‖ :=
      (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg x) (hv i)).mp (hvn i)
    have hh : F (v i) ≤ (‖x‖ : ℝ) • F 1 := by
      simpa only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.map_smul_of_tower] using hmono hbound
    calc
      ‖F (v i)‖ ≤ ‖(‖x‖ : ℝ) • F 1‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hh (hpos _ (hv i))
      _ = ‖x‖ * ‖F 1‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
      _ ≤ ‖x‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit (norm_nonneg x)
  have hFx : F x = ∑ i : Fin 4, Complex.I ^ (i : ℕ) • F (v i) := by
    rw [hx, map_sum]
    exact Finset.sum_congr rfl (fun i _ => F.map_smul _ _)
  rw [hFx]
  calc
    ‖∑ i : Fin 4, Complex.I ^ (i : ℕ) • F (v i)‖ ≤
        ∑ i : Fin 4, ‖Complex.I ^ (i : ℕ) • F (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖x‖ := Finset.sum_le_sum (fun i _ => by
      simpa only [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul] using hout i)
    _ = 4 * ‖x‖ := by simp [nsmul_eq_mul]

end ExpectationGap.CentralCarrierFinitePrefix

