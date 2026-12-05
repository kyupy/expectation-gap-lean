import OrthogonalPartialIsometrySum

/-!
# An infinite projection contains a properly infinite corner

A defect projection of a nonunitary partial isometry has orthogonal
forward translates. Taking the closed sum of those translates, their
even and odd copies give two isometries in that actual corner.
No central comparison or classification theorem is assumed.
-/

noncomputable section
open ContinuousLinearMap Set
open scoped Classical

namespace ExpectationGap.InfiniteProjectionCorner

open CentralSupport OrthogonalPartialIsometrySum
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Murray--von Neumann finiteness inside the original represented algebra. -/
def IsFinite (M : VonNeumannAlgebra H) (p : Op) : Prop :=
  ∀ u ∈ M, star u * u = p → p * u = u → u * star u = p

/-- Actual witnesses of proper infiniteness supported in the corner. -/
def IsProperlyInfinite (M : VonNeumannAlgebra H) (p : Op) : Prop :=
  ∃ u ∈ M, ∃ v ∈ M, star u * u = p ∧ star v * v = p ∧
    p * u = u ∧ p * v = v ∧ star v * u = 0

/-- The right support equation is forced by the initial projection,
so it need not be added to the definitions. -/
theorem mul_initial_eq_self {u p : Op} (hp : IsStarProjection p) (hu : star u * u = p) :
    u * p = u := by
  have hpp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
  have h : u * (1 - p) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq]
    calc
      _ = ((1 - p) * (star u * u)) * (1 - p) := by simp only [mul_assoc]
      _ = 0 := by rw [hu, hpp, zero_mul]
  exact (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h)).symm

/-- The final projection of an operator with a projected initial
support is again a projection. -/
theorem final_isProjection {u p : Op} (hp : IsStarProjection p) (hu : star u * u = p) :
    IsStarProjection (u * star u) := by
  rw [isStarProjection_iff']
  refine ⟨?_, by simp only [star_mul, star_star]⟩
  calc
    (u * star u) * (u * star u) = (u * (star u * u)) * star u := by simp only [mul_assoc]
    _ = u * star u := by rw [hu, mul_initial_eq_self hp hu]

private theorem star_right {u p : Op} (hp : IsStarProjection p) (h : p * u = u) :
    star u * p = star u := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star h

private theorem cover_range_star_image {I : Type*} (f : I → Op) :
    star '' (Set.range f) = Set.range (fun i => star (f i)) := by
  ext a; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨f i, ⟨i, rfl⟩, rfl⟩

/-- Starting with a defective corner isometry, cut out a nonzero
subprojection supporting two orthogonal isometries. -/
theorem exists_properlyInfinite_below_infinite (M : VonNeumannAlgebra H)
    {p : Op} (hpM : p ∈ M) (hp : IsStarProjection p) (hinf : ¬ IsFinite M p) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ p * q = q ∧ IsProperlyInfinite M q := by
  classical
  obtain ⟨u, huM, hu, hpu, hdefect⟩ := by
    simpa only [IsFinite, not_forall, not_imp] using hinf
  let c := u * star u
  have hc : IsStarProjection c := final_isProjection hp hu
  have hpc : p * c = c := by rw [← mul_assoc, hpu]
  have hcp : c * p = c := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hc.isSelfAdjoint.star_eq] using congrArg star hpc
  let d := p - c
  have hd : IsStarProjection d := hc.sub_of_mul_eq_left hp hcp
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm (show c ≠ p from hdefect))
  have hdM : d ∈ M := sub_mem hpM (mul_mem huM (star_mem huM))
  have hdu : d * u = 0 := by
    change (p - u * star u) * u = 0
    rw [sub_mul, hpu, mul_assoc, hu, mul_initial_eq_self hp hu, sub_self]
  have hpd : p * d = d := by
    change p * (p - c) = p - c
    rw [mul_sub, hp.isIdempotentElem.eq, hpc]
  let w (i : ℕ) := u ^ i * d
  have hw0 : w 0 = d := by simp [w]
  have hwS (i : ℕ) : w (i + 1) = u * w i := by simp only [w, pow_succ', mul_assoc]
  have hwM (i : ℕ) : w i ∈ M := mul_mem (pow_mem huM i) hdM
  have hpw (i : ℕ) : p * w i = w i := by
    cases i with
    | zero => rw [hw0, hpd]
    | succ i => rw [hwS i, ← mul_assoc, hpu]
  have hwd (i : ℕ) : w i * d = w i := by
    simp only [w, mul_assoc, hd.isIdempotentElem.eq]
  have hstep (i j : ℕ) : star (w (i+1)) * w (j+1) = star (w i) * w j := by
    rw [hwS, hwS, star_mul]
    calc
      _ = star (w i) * ((star u * u) * w j) := by simp only [mul_assoc]
      _ = _ := by rw [hu, hpw]
  have hzero (i : ℕ) : star (w 0) * w (i+1) = 0 := by
    rw [hw0, hwS, hd.isSelfAdjoint.star_eq, ← mul_assoc, hdu, zero_mul]
  have hgram (i j : ℕ) : star (w i) * w j = if i = j then d else 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simp only [hw0, hd.isSelfAdjoint.star_eq, hd.isIdempotentElem.eq, ite_true]
      | succ j =>
        rw [ite_eq_right (show 0 ≠ j.succ by omega)]
        exact hzero j
    | succ i ih =>
      cases j with
      | zero => simpa only [star_mul, star_star, star_zero, Nat.succ_ne_zero, ↓reduceIte]
          using congrArg star (hzero i)
      | succ j =>
        by_cases h : i = j
        · subst j; simp only [hstep, ih, ite_true]
        · have hn : i.succ ≠ j.succ := by omega
          rw [hstep, ih, ite_eq_right h, ite_eq_right hn]
  let R (i : ℕ) := w i * star (w i)
  have hgdiag (i : ℕ) : star (w i) * w i = d := by simp [hgram]
  have hrproj (i : ℕ) : IsStarProjection (R i) := final_isProjection hd (hgdiag i)
  have horth (i j : ℕ) (hij : i ≠ j) : R i * R j = 0 := by
    calc
      _ = w i * (star (w i) * w j) * star (w j) := by simp only [R, mul_assoc]
      _ = 0 := by rw [hgram, ite_eq_right hij, mul_zero, zero_mul]
  let C : Set Op := Set.range (fun i => star (w i))
  let q := coverProjection C
  have hqM : q ∈ M := coverProjection_mem M (by rintro _ ⟨i, rfl⟩; exact star_mem (hwM i))
  have hq := coverProjection_projection C
  have hqR (i : ℕ) : q * R i = R i := by
    simpa only [R, star_star] using coverProjection_mul_initial
      (C := C) (show star (w i) ∈ C from Set.mem_range_self i)
  have hq0 : q ≠ 0 := by
    intro hqz
    have hh := hqR 0
    rw [hqz, zero_mul] at hh
    exact hd0 (by simpa only [R, hw0, hd.isSelfAdjoint.star_eq, hd.isIdempotentElem.eq] using hh.symm)
  have hpq : p * q = q := carrier_mul_coverProjection hp (by
    rintro _ ⟨i, rfl⟩
    exact star_right hp (hpw i))
  let a (b n : ℕ) : Op := w (2*n+b) * star (w n)
  have haM (b n : ℕ) : a b n ∈ M := mul_mem (hwM _) (star_mem (hwM n))
  have hai (b n : ℕ) : star (a b n) * a b n = R n := by
    simp only [a, star_mul, star_star]
    calc
      _ = (w n * (star (w (2*n+b)) * w (2*n+b))) * star (w n) := by simp only [mul_assoc]
      _ = _ := by rw [hgdiag, hwd]
  have haf (b n : ℕ) : a b n * star (a b n) = R (2*n+b) := by
    simp only [a, star_mul, star_star]
    calc
      _ = (w (2*n+b) * (star (w n) * w n)) * star (w (2*n+b)) := by simp only [mul_assoc]
      _ = _ := by rw [hgdiag, hwd]
  have hapi (b n : ℕ) : a b n * star (a b n) * a b n = a b n := by
    rw [mul_assoc, hai]
    change (w (2*n+b) * star (w n)) * (w n * star (w n)) = _
    calc
      _ = (w (2*n+b) * (star (w n) * w n)) * star (w n) := by simp only [mul_assoc]
      _ = a b n := by rw [hgdiag, hwd]
  let Q (b : ℕ) := coverProjection (Set.range (fun n => star (a b n)))
  have hQI (b : ℕ) : IsStarProjection (Q b) := coverProjection_projection _
  have hsum (b : ℕ) : ∃ V ∈ M, star V * V = q ∧ V * star V = Q b := by
    let A := Set.range (a b)
    have hM : A ⊆ M := by rintro _ ⟨n, rfl⟩; exact haM b n
    have hπ : ∀ x ∈ A, x * star x * x = x := by rintro _ ⟨n, rfl⟩; exact hapi b n
    have hoi : A.Pairwise fun x y => (star x * x) * (star y * y) = 0 := by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hnm
      rw [hai, hai]
      exact horth n m (fun h => hnm (congrArg (a b) h))
    have hof : A.Pairwise fun x y => (x * star x) * (y * star y) = 0 := by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hnm
      rw [haf, haf]
      exact horth _ _ (fun h => hnm (congrArg (a b) (show n = m by omega)))
    obtain ⟨V, hVM, hVi, hVf⟩ := exists_orthogonal_sum M A hM hπ hoi hof
    have he : coverProjection A = q := cover_range_congr (fun n => by rw [hai, star_star])
    exact ⟨V, hVM, hVi.trans he, hVf.trans (by rw [show A = Set.range (a b) from rfl, cover_range_star_image])⟩
  have hqQ (b : ℕ) : q * Q b = Q b := by
    apply carrier_mul_coverProjection hq
    rintro _ ⟨n, rfl⟩
    have hqA : q * a b n = a b n := by
      calc
        _ = q * (a b n * star (a b n) * a b n) := congrArg (q * ·) (hapi b n).symm
        _ = q * (R (2*n+b) * a b n) := congrArg (fun t => q * (t * a b n)) (haf b n)
        _ = (q * R (2*n+b)) * a b n := (mul_assoc _ _ _).symm
        _ = a b n := by rw [hqR, ← haf, hapi]
    exact star_right hq hqA
  have hQ10 : Q 1 * Q 0 = 0 := by
    have hp0 (n : ℕ) : R (2*n+1) * Q 0 = 0 := by
      apply annihilates_cover
      rintro _ ⟨m, rfl⟩
      rw [star_star, haf]
      exact horth _ _ (by omega)
    have h0p (n : ℕ) : Q 0 * R (2*n+1) = 0 := by
      simpa only [star_mul, star_zero, (hQI 0).isSelfAdjoint.star_eq,
        (hrproj (2*n+1)).isSelfAdjoint.star_eq] using congrArg star (hp0 n)
    have hz : Q 0 * Q 1 = 0 := by
      apply annihilates_cover
      rintro _ ⟨n, rfl⟩
      rw [star_star, haf]
      exact h0p n
    simpa only [star_mul, star_zero, (hQI 0).isSelfAdjoint.star_eq,
      (hQI 1).isSelfAdjoint.star_eq] using congrArg star hz
  obtain ⟨V₀, hV₀m, hV₀i, hV₀f⟩ := hsum 0
  obtain ⟨V₁, hV₁m, hV₁i, hV₁f⟩ := hsum 1
  have hV₀π : V₀ * star V₀ * V₀ = V₀ := by rw [mul_assoc, hV₀i, mul_initial_eq_self hq hV₀i]
  have hV₁π : V₁ * star V₁ * V₁ = V₁ := by rw [mul_assoc, hV₁i, mul_initial_eq_self hq hV₁i]
  have hqV (b : ℕ) (V : Op) (hVf : V * star V = Q b)
      (hVπ : V * star V * V = V) : q * V = V := by
    calc
      _ = q * ((V * star V) * V) := congrArg (q * ·) hVπ.symm
      _ = (q * Q b) * V := by rw [hVf, mul_assoc]
      _ = V := by rw [hqQ, ← hVf, hVπ]
  exact ⟨q, hqM, hq, hq0, hpq, V₀, hV₀m, V₁, hV₁m, hV₀i, hV₁i, hqV 0 V₀ hV₀f hV₀π, hqV 1 V₁ hV₁f hV₁π,
    orthogonal_final_star_mul hV₁π hV₀π (by rw [hV₁f, hV₀f, hQ10])⟩

end ExpectationGap.InfiniteProjectionCorner
