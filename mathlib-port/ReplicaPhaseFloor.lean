import ReplicaDiagonalEstimate
import ReplicaFloorLimit

/-! The finite hypothesis of the limit lemma follows from genuine
C⋆-matrix floors on the cloned effect. This proof includes both replica
normalizations, and bounds the twirl's whole zero-grade sector. -/
open CStarMatrix Filter
open scoped BigOperators Topology ComplexOrder
namespace ExpectationGap.ReplicaPhaseFloor
open ReplicaMatrixCompression ReplicaReversal ReplicaDiagonalEstimate CubeRootOrientation ReplicaFloorLimit
noncomputable section
set_option linter.unusedSectionVars false
variable {d I A B : Type*} [Fintype d] [DecidableEq d]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private abbrev Mat (i V : Type*) := CStarMatrix i i V
private abbrev Big (k : ℕ) (d V : Type*) := CStarMatrix (Fin k × d) (Fin k × d) V

def observe (ℓ : d × d → B →L[ℂ] ℂ) (Y : Mat d B) : ℝ :=
  ∑ p : d × d, (ℓ p (Y p.1 p.2)).re

private theorem re_inv_smul {k : ℕ} (z : ℂ) :
    (((k : ℂ)⁻¹) • z).re = (k : ℝ)⁻¹*z.re := by
  change ((k : ℂ)⁻¹ * z).re = _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

theorem scaled_observe_collapse {k : ℕ} (hk : 0 < k) (ℓ : d × d → B →L[ℂ] ℂ) (Y : Big k d B) :
    (k:ℝ)^2 * observe ℓ (collapse Y) =
      ∑ p : d × d, ∑ r : Fin k, ∑ s : Fin k, (k:ℝ) * (ℓ p (Y (r,p.1) (s,p.2))).re := by
  have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [observe, collapse_apply, map_smul, map_sum, re_inv_smul, Complex.re_sum,
    ← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp

/-- A finite, normalized matrix floor implies the raw scalar replica
inequality. No triangular hypothesis and no limiting argument occurs here. -/
theorem finite_phase_observation (k : ℕ) (hk : 0 < k) (f : Fin k × d → I)
    (T : Big k d A →L[ℂ] Big k d B) (q : I → I → A →L[ℂ] B)
    (C : ℝ) (hC : ‖T‖ ≤ C)
    (hentry : ∀ (u v : Fin k × d), u ≠ v → ∀ x : A,
      T (ofMatrix (Matrix.single u v x)) u v = q (f u) (f v) x)
    (X : Mat d A) (Y : Mat d B) (δ : ℝ)
    (hfloor : clone k Y - (δ : ℂ) • 1 ≤ phaseTwirl T (clone k X))
    (ℓ : d × d → B →L[ℂ] ℂ) (hℓ : Monotone (observe ℓ)) :
    (k:ℝ)^2 * observe ℓ (Y - (δ:ℂ) • 1) ≤
      total (fun p i j => (ℓ p (q i j (X p.1 p.2))).re)
        ((∑ p : d × d, ‖ℓ p‖) * (C * ‖X‖)) f := by
  classical
  let F := phaseTwirl T (clone k X)
  have hc : (k:ℝ)^2 * observe ℓ (Y-(δ:ℂ) • 1) ≤ (k:ℝ)^2 * observe ℓ (collapse F) :=
    mul_le_mul_of_nonneg_left (hℓ (collapse_floor hk δ Y F hfloor)) (sq_nonneg _)
  apply hc.trans
  rw [scaled_observe_collapse hk]
  unfold total
  apply Finset.sum_le_sum; intro p _
  apply Finset.sum_le_sum; intro r _
  apply Finset.sum_le_sum; intro s _
  unfold term
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
  by_cases h : (r,p.1) = (s,p.2)
  · rw [ite_eq_left h]
    have hdiag : ‖F (r,p.1) (s,p.2)‖ ≤ C * ‖X‖ / (k:ℝ) := by
      rw [← h]
      exact (norm_phaseTwirl_clone_diagonal_le _ _ _ _).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) hkR.le)
    have hl := (Complex.re_le_norm _).trans ((ℓ p).le_opNorm (F (r,p.1) (s,p.2)))
    have hbound := hl.trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))
    have hsum : ‖ℓ p‖ ≤ ∑ t : d × d, ‖ℓ t‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
    calc
      _ ≤ (k:ℝ) * (‖ℓ p‖ * (C * ‖X‖ / (k:ℝ))) := mul_le_mul_of_nonneg_left hbound hkR.le
      _ = ‖ℓ p‖ * (C*‖X‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg ((norm_nonneg _).trans hC) (norm_nonneg _))
  · rw [ite_eq_right h]
    have he : F (r,p.1) (s,p.2) = (k:ℂ)⁻¹ • q (f (r,p.1)) (f (s,p.2)) (X p.1 p.2) := by
      change phaseTwirl T (clone k X) (r,p.1) (s,p.2) = _
      rw [phaseTwirl_offDiagonal _ _ _ _ h,hentry _ _ h]
      change q _ _ ((k:ℂ)⁻¹ • X p.1 p.2) = _
      exact map_smul _ _ _
    rw [he,map_smul,re_inv_smul,← mul_assoc,mul_inv_cancel₀ hkR.ne',one_mul]

/-- The original δ survives the common limits for every monotone
entrywise WOT observation; the finite hypotheses are now about the
actual corner maps, their inputs and their norms, with an exact
formula for each oriented coefficient. -/
theorem phase_floor_at_iterated_limit
    (L : Filter I) [L.NeBot] (hfree : ∀ a, ∀ᶠ b in L, a ≠ b)
    (X : Mat d A) (Y : Mat d B) (δ C : ℝ)
    (q : I → I → A →L[ℂ] B) (ℓ : d × d → B →L[ℂ] ℂ) (hℓ : Monotone (observe ℓ))
    (m : d × d → I → ℝ) (t : d × d → ℝ) (flip : d × d → d × d)
    (hswap : ∀ p a b, (ℓ p (q b a (X p.1 p.2))).re =
      (ℓ (flip p) (q a b (X (flip p).1 (flip p).2))).re)
    (hin : ∀ p a, Tendsto (fun b => (ℓ p (q a b (X p.1 p.2))).re) L (𝓝 (m p a)))
    (hout : ∀ p, Tendsto (m p) L (𝓝 (t p)))
    (hcorner : ∀ (k : ℕ), 0 < k → ∀ f : Fin k × d → I, Function.Injective f →
      ∃ T : Big k d A →L[ℂ] Big k d B, ‖T‖ ≤ C ∧
        (∀ u v, u ≠ v → ∀ x : A, T (ofMatrix (Matrix.single u v x)) u v = q (f u) (f v) x) ∧
        clone k Y - (δ:ℂ) • 1 ≤ phaseTwirl T (clone k X)) :
    observe ℓ (Y - (δ:ℂ) • 1) ≤ ∑ p, (t p + t (flip p)) / 2 := by
  apply limit_floor_of_finite_replicas L hfree (fun p i j => (ℓ p (q i j (X p.1 p.2))).re)
    m t flip hswap hin hout ((∑ p : d × d, ‖ℓ p‖) * (C * ‖X‖))
  intro k hk f hf
  obtain ⟨T,hC,hentry,hfloor⟩ := hcorner k hk f hf
  exact finite_phase_observation k hk f T q C hC hentry X Y δ hfloor ℓ hℓ

end
end ExpectationGap.ReplicaPhaseFloor
