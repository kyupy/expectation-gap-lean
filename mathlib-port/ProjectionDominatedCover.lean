import CentralSupportColumns
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The order-theoretic portion of local domination. A projection-null
positive functional has complete additivity for the orthogonal family.
Faithfulness of the comparison measure then provides a covering by
projections on which that functional is dominated. -/
noncomputable section
open Set

namespace ExpectationGap.ProjectionDominatedCover

variable {P : Type*} [PartialOrder P] [OrderBot P]

structure ProjectionSystem where
  orth : P → P → Prop
  symm : ∀ {p q : P}, orth p q → orth q p
  not_orth_self : ∀ p : P, p ≠ ⊥ → ¬orth p p
  cover : Set P → P
  leCover : ∀ (S : Set P) (x : P), x ∈ S → x ≤ cover S
  coverLe : ∀ (S : Set P) (p : P), (∀ x ∈ S, x ≤ p) → cover S ≤ p
  exists_residual : ∀ (q p : P), q ≤ p → q ≠ p →
    ∃ r ≤ p, r ≠ ⊥ ∧ ∀ x ≤ q, ∀ y ≤ r, orth y x

def Additive (D : ProjectionSystem (P := P)) (m : P → ℝ) : Prop :=
  ∀ S : Set P, S.Pairwise D.orth → HasSum (fun x : S => m x.val) (m (D.cover S))

def Good (f g : P → ℝ) (p : P) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≤ p, f r ≤ C * g r

set_option maxHeartbeats 800000 in
theorem exists_good_below (D : ProjectionSystem (P := P))
    (f g : P → ℝ) (hf : Additive D f) (hg : Additive D g)
    (h0f : f ⊥ = 0) (h0g : g ⊥ = 0)
    (hgpos : ∀ p : P, p ≠ ⊥ → 0 < g p)
    (p : P) (hp : p ≠ ⊥) :
    ∃ r ≤ p, r ≠ ⊥ ∧ Good f g r := by
  classical
  let C := max 0 (f p / g p) + 1
  have hC : 0 ≤ C := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hCp : f p < C * g p := (div_lt_iff₀ (hgpos p hp)).mp
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one))
  by_contra! hbad
  let allowed : Set P := {r | r ≤ p ∧ C * g r < f r}
  obtain ⟨S,hS,horth,hmax⟩ := ExpectationGap.CentralSupport.exists_maximal_pairwise allowed D.orth
  have hSp : D.cover S ≤ p := D.coverLe S p fun x hx => (hS hx).1
  have hSp' : D.cover S = p := by
    by_contra hn
    obtain ⟨r,hrp,hr0,horthR⟩ := D.exists_residual (D.cover S) p hSp hn
    have hfail : ¬ (∀ q ≤ r, f q ≤ C * g q) := fun hc => hbad r hrp hr0 ⟨C,hC,hc⟩
    push Not at hfail
    obtain ⟨q,hqr,hq⟩ := hfail
    have hqS : q ∈ S := hmax q ⟨hqr.trans hrp,hq⟩
      fun y hy _ => ⟨horthR y (D.leCover S y hy) q hqr,
        D.symm (horthR y (D.leCover S y hy) q hqr)⟩
    have hqq : D.orth q q := horthR q (D.leCover S q hqS) q hqr
    -- A residual cannot be nonzero and also below the covered projection.
    -- Orthogonal self-pairs are excluded by the admissible set's positive weight.
    exact False.elim (by
      have hq0 : q ≠ ⊥ := by
        intro e
        subst q
        simp [h0f,h0g] at hq
      exact (D.not_orth_self q hq0) hqq)
  have hhf := hf S horth
  have hhg := (hg S horth).mul_left C
  have hle : C * g (D.cover S) ≤ f (D.cover S) :=
    by
      rw [← hhg.tsum_eq, ← hhf.tsum_eq]
      exact Summable.tsum_le_tsum (fun i : S => ((hS i.property).2).le) hhg.summable hhf.summable
  rw [hSp'] at hle
  exact hCp.not_ge hle

set_option maxHeartbeats 800000 in
theorem good_cover (D : ProjectionSystem (P := P)) [OrderTop P]
    (f g : P → ℝ) (hf : Additive D f) (hg : Additive D g)
    (h0f : f ⊥ = 0) (h0g : g ⊥ = 0)
    (hgpos : ∀ p : P, p ≠ ⊥ → 0 < g p) :
    ∃ S : Set P, (∀ p ∈ S, p ≠ ⊥ ∧ Good f g p) ∧ S.Pairwise D.orth ∧ D.cover S = ⊤ := by
  classical
  let allowed : Set P := {p | p ≠ ⊥ ∧ Good f g p}
  obtain ⟨S,hS,horth,hmax⟩ := ExpectationGap.CentralSupport.exists_maximal_pairwise allowed D.orth
  refine ⟨S,hS,horth,?_⟩
  by_contra hn
  obtain ⟨r,_,hr0,horthR⟩ := D.exists_residual (D.cover S) ⊤ le_top hn
  obtain ⟨q,hqr,hq0,hq⟩ := exists_good_below D f g hf hg h0f h0g hgpos r hr0
  have hqS : q ∈ S := hmax q ⟨hq0,hq⟩
    fun y hy _ => ⟨horthR y (D.leCover S y hy) q hqr,
      D.symm (horthR y (D.leCover S y hy) q hqr)⟩
  exact D.not_orth_self q hq0 (horthR q (D.leCover S q hqS) q hqr)

end ExpectationGap.ProjectionDominatedCover
#print axioms ExpectationGap.ProjectionDominatedCover.good_cover
