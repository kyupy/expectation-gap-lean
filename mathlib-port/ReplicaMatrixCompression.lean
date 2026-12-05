import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact normalized constant-replica embedding and compression on actual
C⋆-matrices. No orthogonality, positivity or order assumption on the
middle map is needed to pull back an effect floor. -/

open scoped BigOperators ComplexOrder CStarAlgebra Matrix
set_option linter.unusedSectionVars false
open CStarMatrix
namespace ExpectationGap.ReplicaMatrixCompression
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
local notation "Small" => CStarMatrix d d A
local notation "Big" k => CStarMatrix (Fin k × d) (Fin k × d) A

def block {k : ℕ} (Y : Big k) (r s : Fin k) : Small :=
  ofMatrix (fun a b => Y (r,a) (s,b))

def clone (k : ℕ) (X : Small) : Big k :=
  ofMatrix (fun p q => (k : ℂ)⁻¹ • X p.2 q.2)

def collapse {k : ℕ} (Y : Big k) : Small :=
  (k : ℂ)⁻¹ • ∑ r, ∑ s, block Y r s

theorem collapse_apply {k : ℕ} (Y : Big k) (a b : d) :
    collapse Y a b = (k : ℂ)⁻¹ • ∑ r : Fin k, ∑ s : Fin k, Y (r,a) (s,b) := by
  let ev : Small →ₗ[ℂ] A :=
    { toFun := fun X => X a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev ((k : ℂ)⁻¹ • ∑ r, ∑ s, block Y r s) = _
  simp only [map_smul, map_sum]
  rfl

private theorem block_mul {k : ℕ} (Y Z : Big k) (r s : Fin k) :
    block (Y * Z) r s = ∑ t, block Y r t * block Z t s := by
  apply CStarMatrix.ext; intro a b
  let ev : Small →ₗ[ℂ] A :=
    { toFun := fun X => X a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ((Y * Z) (r,a) (s,b)) = ev (∑ t, block Y r t * block Z t s)
  simp only [map_sum, CStarMatrix.mul_apply, Fintype.sum_prod_type]
  rfl

private theorem block_star {k : ℕ} (Y : Big k) (r s : Fin k) :
    block (star Y) r s = star (block Y s r) := rfl

private theorem ext_block {k : ℕ} {Y Z : Big k} (h : ∀ r s, block Y r s = block Z r s) :
    Y = Z := by
  apply CStarMatrix.ext; rintro ⟨r,a⟩ ⟨s,b⟩
  exact congrArg (fun (X : Small) => X a b) (h r s)

private theorem block_clone {k : ℕ} (X : Small) (r s : Fin k) :
    block (clone k X) r s = (k : ℂ)⁻¹ • X := rfl

theorem clone_star {k : ℕ} (X : Small) : clone k (star X) = star (clone k X) := by
  apply ext_block; intro r s
  rw [block_star, block_clone, block_clone, star_smul]
  simp

theorem clone_mul {k : ℕ} (hk : 0 < k) (X Z : Small) :
    clone k (X * Z) = clone k X * clone k Z := by
  have h : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  apply ext_block; intro r s
  rw [block_mul]
  simp only [block_clone, CStarMatrix.smul_mul, CStarMatrix.mul_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_inv_cancel_left₀ h]

theorem collapse_clone {k : ℕ} (hk : 0 < k) (X : Small) : collapse (clone k X) = X := by
  have h : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [collapse, block_clone, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ h, inv_mul_cancel₀ h, one_smul]

private theorem block_one {k : ℕ} (r s : Fin k) :
    block (1 : Big k) r s = if r = s then 1 else 0 := by
  apply CStarMatrix.ext; intro a b
  by_cases h : r = s
  · subst s; simp [block, CStarMatrix.one_apply]; rfl
  · simp [block, h]; rfl

theorem collapse_one {k : ℕ} (hk : 0 < k) : collapse (1 : Big k) = (1 : Small) := by
  have h : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [collapse, block_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h]

private theorem block_sub {k : ℕ} (Y Z : Big k) (r s : Fin k) :
    block (Y-Z) r s = block Y r s - block Z r s := rfl

private theorem block_smul {k : ℕ} (c : ℂ) (Y : Big k) (r s : Fin k) :
    block (c • Y) r s = c • block Y r s := rfl

theorem collapse_sub {k : ℕ} (Y Z : Big k) :
    collapse (Y-Z) = collapse Y - collapse Z := by
  simp only [collapse, block_sub, Finset.sum_sub_distrib, smul_sub]

theorem collapse_smul {k : ℕ} (c : ℂ) (Y : Big k) :
    collapse (c • Y) = c • collapse Y := by
  simp only [collapse, block_smul, ← Finset.smul_sum, smul_comm (k : ℂ)⁻¹ c]

theorem collapse_gram {k : ℕ} (Y : Big k) :
    collapse (star Y * Y) = (k : ℂ)⁻¹ • ∑ t : Fin k,
      star (∑ r, block Y t r) * (∑ s, block Y t s) := by
  unfold collapse
  congr 1
  simp only [block_mul, block_star, star_sum, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ r, ∑ t, ∑ s, star (block Y t r) * block Y t s := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ t, ∑ r, ∑ s, star (block Y t r) * block Y t s := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem collapse_zero {k : ℕ} : collapse (0 : Big k) = (0 : Small) := by
  apply CStarMatrix.ext; intro a b; simp [collapse_apply]

private theorem collapse_add {k : ℕ} (Y Z : Big k) : collapse (Y+Z) = collapse Y + collapse Z := by
  apply CStarMatrix.ext; intro a b
  simp only [CStarMatrix.add_apply, collapse_apply, Finset.sum_add_distrib, smul_add]

theorem collapse_nonneg {k : ℕ} {Y : Big k} (hY : 0 ≤ Y) : 0 ≤ collapse Y := by
  rw [StarOrderedRing.nonneg_iff] at hY
  induction hY using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [collapse_gram]
    apply smul_nonneg _ (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _)
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg k : 0 ≤ (k : ℝ))))
  | zero => rw [collapse_zero]
  | add y z _ _ hy hz => simpa only [collapse_add] using add_nonneg hy hz

theorem collapse_mono {k : ℕ} {Y Z : Big k} (h : Y ≤ Z) : collapse Y ≤ collapse Z := by
  apply sub_nonneg.mp
  rw [← collapse_sub]
  exact collapse_nonneg (sub_nonneg.mpr h)

theorem clone_nonneg {k : ℕ} (hk : 0 < k) {X : Small} (hX : 0 ≤ X) : 0 ≤ clone k X := by
  rw [StarOrderedRing.nonneg_iff] at hX
  induction hX using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [clone_mul hk, clone_star]
    exact star_mul_self_nonneg _
  | zero =>
    have h : clone k (0 : Small) = 0 := by
      apply ext_block; intro r s
      change (k : ℂ)⁻¹ • (0 : Small) = 0
      exact smul_zero _
    rw [h]
  | add y z _ _ hy hz =>
    have he : clone k (y+z) = clone k y + clone k z := by
      apply CStarMatrix.ext; intro i j
      change (k : ℂ)⁻¹ • (y i.2 j.2 + z i.2 j.2) = _
      exact smul_add _ _ _
    rw [he]; exact add_nonneg hy hz

theorem clone_le_one {k : ℕ} (hk : 0 < k) {X : Small} (hX : X ≤ 1) : clone k X ≤ 1 := by
  have hp : IsStarProjection (clone k (1 : Small)) := by
    constructor
    · change clone k 1 * clone k 1 = clone k 1
      rw [← clone_mul hk, one_mul]
    · rw [IsSelfAdjoint, ← clone_star, star_one]
  have hsub : clone k (1-X) = clone k 1 - clone k X := by
    apply ext_block; intro r s; simp only [block_sub, block_clone, smul_sub]
  have hc := clone_nonneg hk (sub_nonneg.mpr hX)
  rw [hsub] at hc
  exact (sub_nonneg.mp hc).trans (sub_nonneg.mp hp.one_sub_nonneg)

theorem collapse_floor {k : ℕ} (hk : 0 < k) (δ : ℝ) (X : Small) (Z : Big k)
    (hZ : clone k X - (δ : ℂ) • 1 ≤ Z) :
    X - (δ : ℂ) • (1 : Small) ≤ collapse Z := by
  simpa only [collapse_sub, collapse_smul, collapse_clone hk, collapse_one hk] using collapse_mono hZ

end
end ExpectationGap.ReplicaMatrixCompression
