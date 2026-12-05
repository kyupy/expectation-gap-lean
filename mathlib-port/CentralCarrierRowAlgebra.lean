import CentralCarrierFinitePrefix

/-!
# Algebra of the finite corner-expectation prefixes

A row of partial isometries with orthogonal finals and initials below `p`
is enough. The initials need not equal `p` and the index type need not be
countable. We compute the compression, retraction and both supported
bimodule laws of the actual finite double sum.
-/

noncomputable section
open scoped BigOperators

namespace ExpectationGap.CentralCarrierRow

variable {A D ι : Type*} [CStarAlgebra A] [CStarAlgebra D]

/-- Range-oriented row: `v i` goes from the corner towards the carrier. -/
structure Row (p : D) (ι : Type*) where
  v : ι → D
  right_support : ∀ i, v i * p = v i
  cube : ∀ i, v i * star (v i) * v i = v i
  orth : ∀ i k, i ≠ k → star (v i) * v k = 0

variable {p : D} (r : Row p ι)

def q (F : Finset ι) : D := ∑ i ∈ F, r.v i * star (r.v i)

theorem q_projection (F : Finset ι) : IsStarProjection (q r F) := by
  have h (i : ι) : IsStarProjection (r.v i * star (r.v i)) := by
    constructor
    · change (r.v i * star (r.v i)) * (r.v i * star (r.v i)) = _
      rw [← mul_assoc, r.cube]
    · change star (r.v i * star (r.v i)) = _
      rw [star_mul, star_star]
  apply IsStarProjection.sum (fun i _ => h i)
  intro i _ k _ hik
  apply ((h i).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (h k).isSelfAdjoint).mpr
  calc
    _ = r.v i * (star (r.v i) * r.v k) * star (r.v k) := by simp only [mul_assoc]
    _ = 0 := by rw [r.orth i k hik, mul_zero, zero_mul]

theorem q_mul_v [DecidableEq ι] (F : Finset ι) (k : ι) :
    q r F * r.v k = if k ∈ F then r.v k else 0 := by
  rw [q, Finset.sum_mul]
  have h (i : ι) (hik : i ≠ k) : r.v i * star (r.v i) * r.v k = 0 := by
    rw [mul_assoc, r.orth i k hik, mul_zero]
  by_cases hk : k ∈ F
  · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem k hk (fun i _ hik => h i hik), r.cube]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero (fun i hi => h i (fun he => hk (he ▸ hi)))

theorem star_v_mul_q [DecidableEq ι] (F : Finset ι) (k : ι) :
    star (r.v k) * q r F = if k ∈ F then star (r.v k) else 0 := by
  have he := congrArg star (q_mul_v r F k)
  by_cases hk : k ∈ F <;>
    simpa only [hk, ite_true, ite_false, star_mul, (q_projection r F).isSelfAdjoint.star_eq, star_zero] using he

theorem q_absorb {F G : Finset ι} (hFG : F ⊆ G) :
    q r G * q r F = q r F ∧ q r F * q r G = q r F := by
  classical
  have h : q r G * q r F = q r F := by
    change q r G * (∑ i ∈ F, r.v i * star (r.v i)) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, q_mul_v, ite_eq_left (hFG hi)]
  exact ⟨h, by simpa only [star_mul, (q_projection r F).isSelfAdjoint.star_eq,
    (q_projection r G).isSelfAdjoint.star_eq] using congrArg star h⟩

variable (j : D →⋆ₐ[ℂ] A) (T : A →L[ℂ] D)

def entry (i k : ι) (X : A) := j (star (r.v i)) * X * j (r.v k)

/-- The finite finiteMap, bundled as a continuous linear map at the time it is defined. -/
def finiteMap (F : Finset ι) : A →L[ℂ] D :=
  ∑ i ∈ F, ∑ k ∈ F,
    ((ContinuousLinearMap.mulLeftRight ℂ D (r.v i) (star (r.v k))).comp T).comp
      (ContinuousLinearMap.mulLeftRight ℂ A (j (star (r.v i))) (j (r.v k)))

theorem prefix_apply (F : Finset ι) (X : A) :
    finiteMap r j T F X = ∑ i ∈ F, ∑ k ∈ F, r.v i * T (entry r j i k X) * star (r.v k) := by
  simp only [finiteMap, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, entry]

theorem prefix_compatible {F G : Finset ι} (hFG : F ⊆ G) (X : A) :
    q r F * finiteMap r j T G X * q r F = finiteMap r j T F X := by
  classical
  let t (i k : ι) := r.v i * T (entry r j i k X) * star (r.v k)
  have h (i k : ι) : q r F * t i k * q r F =
      if i ∈ F then (if k ∈ F then t i k else 0) else 0 := by
    calc
      _ = (q r F * r.v i) * T (entry r j i k X) * (star (r.v k) * q r F) := by simp only [t, mul_assoc]
      _ = _ := by
        rw [q_mul_v, star_v_mul_q]
        by_cases hi : i ∈ F <;> by_cases hk : k ∈ F <;> simp [hi, hk, t]
  simp only [prefix_apply]
  change q r F * (∑ i ∈ G, ∑ k ∈ G, t i k) * q r F = _
  simp only [Finset.mul_sum, Finset.sum_mul, h]
  have hI : G ∩ F = F := Finset.inter_eq_right.mpr hFG
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_mem, hI, t]

theorem entry_supported (hp : IsSelfAdjoint p) (i k : ι) (b : D) :
    p * (star (r.v i) * b * r.v k) * p = star (r.v i) * b * r.v k := by
  have hi : p * star (r.v i) = star (r.v i) := by
    simpa only [star_mul, hp.star_eq] using congrArg star (r.right_support i)
  calc
    _ = (p * star (r.v i)) * b * (r.v k * p) := by simp only [mul_assoc]
    _ = _ := by rw [hi, r.right_support]

theorem prefix_fix (hp : IsSelfAdjoint p)
    (hf : ∀ a : D, p * a * p = a → T (j a) = a) (F : Finset ι) (a : D) :
    finiteMap r j T F (j a) = q r F * a * q r F := by
  have he (i k : ι) : T (entry r j i k (j a)) = star (r.v i) * a * r.v k := by
    rw [entry, ← map_mul, ← map_mul]
    exact hf _ (entry_supported r hp i k a)
  simp only [prefix_apply, he, q, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem entry_left_sum (F : Finset ι) (b : D) (hb : b * q r F = b)
    (X : A) (i l : ι) :
    entry r j i l (j b * X) =
      ∑ k ∈ F, j (star (r.v i) * b * r.v k) * entry r j k l X := by
  calc
    _ = j (star (r.v i)) * j (b * q r F) * X * j (r.v l) := by
      rw [hb]; simp only [entry, mul_assoc]
    _ = _ := by simp only [q, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul, entry, mul_assoc]

private theorem entry_right_sum (F : Finset ι) (b : D) (hb : q r F * b = b)
    (X : A) (i l : ι) :
    entry r j i l (X * j b) =
      ∑ k ∈ F, entry r j i k X * j (star (r.v k) * b * r.v l) := by
  calc
    _ = j (star (r.v i)) * X * j (q r F * b) * j (r.v l) := by
      rw [hb]; simp only [entry, mul_assoc]
    _ = _ := by simp only [q, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul, entry, mul_assoc]

private theorem sum_reverse (F : Finset ι) (f : ι → ι → ι → D) :
    (∑ i ∈ F, ∑ l ∈ F, ∑ k ∈ F, f i l k) =
      ∑ k ∈ F, ∑ l ∈ F, ∑ i ∈ F, f i l k := by
  calc
    _ = ∑ i ∈ F, ∑ k ∈ F, ∑ l ∈ F, f i l k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k ∈ F, ∑ i ∈ F, ∑ l ∈ F, f i l k := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]

theorem prefix_mul_left (hp : IsSelfAdjoint p)
    (hL : ∀ a : D, p * a * p = a → ∀ X, T (j a * X) = a * T X)
    (G : Finset ι) (b : D) (hb₁ : q r G * b = b) (hb₂ : b * q r G = b) (X : A) :
    finiteMap r j T G (j b * X) = b * finiteMap r j T G X := by
  have he (i l : ι) : T (entry r j i l (j b * X)) =
      ∑ k ∈ G, (star (r.v i) * b * r.v k) * T (entry r j k l X) := by
    rw [entry_left_sum r j G b hb₂, map_sum]
    exact Finset.sum_congr rfl (fun k _ => hL _ (entry_supported r hp i k b) _)
  calc
    _ = q r G * b * finiteMap r j T G X := by
      simp only [prefix_apply, he, q, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact sum_reverse G (fun i l k =>
        r.v i * (star (r.v i) * (b * (r.v k * (T (entry r j k l X) * star (r.v l))))))
    _ = _ := by rw [hb₁]

theorem prefix_mul_right (hp : IsSelfAdjoint p)
    (hR : ∀ a : D, p * a * p = a → ∀ X, T (X * j a) = T X * a)
    (G : Finset ι) (b : D) (hb₁ : q r G * b = b) (hb₂ : b * q r G = b) (X : A) :
    finiteMap r j T G (X * j b) = finiteMap r j T G X * b := by
  have he (i l : ι) : T (entry r j i l (X * j b)) =
      ∑ k ∈ G, T (entry r j i k X) * (star (r.v k) * b * r.v l) := by
    rw [entry_right_sum r j G b hb₁, map_sum]
    exact Finset.sum_congr rfl (fun k _ => hR _ (entry_supported r hp k l b) _)
  calc
    _ = finiteMap r j T G X * (b * q r G) := by
      simp only [prefix_apply, he, q, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by rw [hb₂]

theorem cut_supported {F G : Finset ι} (hFG : F ⊆ G) (a : D) :
    q r G * (q r F * a * q r F) = q r F * a * q r F ∧
      (q r F * a * q r F) * q r G = q r F * a * q r F := by
  obtain ⟨hl, hr⟩ := q_absorb r hFG
  exact ⟨by simp only [← mul_assoc, hl], by simp only [mul_assoc, hr]⟩

end ExpectationGap.CentralCarrierRow

#print axioms ExpectationGap.CentralCarrierRow.q_projection
#print axioms ExpectationGap.CentralCarrierRow.prefix_compatible
#print axioms ExpectationGap.CentralCarrierRow.prefix_fix
#print axioms ExpectationGap.CentralCarrierRow.prefix_mul_left
#print axioms ExpectationGap.CentralCarrierRow.prefix_mul_right
#print axioms ExpectationGap.CentralCarrierRow.cut_supported
