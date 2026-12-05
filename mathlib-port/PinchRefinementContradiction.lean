import ConcretePinchContraction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Refining pinches and the finite-branch energy contradiction

A cut is a finite orthogonal partition of one projection. Choosing a
refinement independently on each coarse block and flattening its index
preserves orthogonality. The energy of the refined pinch is the sum of
the energies on the coarse diagonal vectors.

The iteration requires local contraction in each corner of each
refinement of the same starting partition. The final adapter obtains
such a contraction from `ConcretePinchContraction` when a concrete
corner, its two representations, and their intertwining embedding into
the ambient correspondence have been supplied. Existence of these
corner models is a separate analytic obligation.
-/

noncomputable section

open scoped BigOperators
open MulOpposite Candidate2Pinch

namespace Candidate2Refinement

local notation "𝓑(" K ")" => (K →L[ℂ] K)

variable {A : Type*} [CStarAlgebra A]

/-- A finite orthogonal decomposition of `p` by star projections. -/
structure Cut (A : Type*) [CStarAlgebra A] (p : A) where
  I : Type
  [finite : Fintype I]
  e : I → A
  projection : ∀ i, IsStarProjection (e i)
  orthogonal : Pairwise fun i j => e i * e j = 0
  sum_eq : ∑ i, e i = p

attribute [instance] Cut.finite

abbrev Partition (A : Type*) [CStarAlgebra A] := Cut A (1 : A)

def Cut.trivial {p : A} (hp : IsStarProjection p) : Cut A p where
  I := PUnit
  e _ := p
  projection _ := hp
  orthogonal := by
    intro i j h
    exact (h (Subsingleton.elim i j)).elim
  sum_eq := by simp

theorem Cut.mul_parent_eq {p : A} (C : Cut A p) (i : C.I) :
    C.e i * p = C.e i := by
  classical
  calc
    _ = C.e i * (∑ j, C.e j) := congrArg (C.e i * ·) C.sum_eq.symm
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact (C.projection i).isIdempotentElem.eq
      · exact fun j _ hji => C.orthogonal hji.symm

theorem Cut.parent_mul_eq {p : A} (C : Cut A p) (i : C.I) :
    p * C.e i = C.e i := by
  classical
  calc
    _ = (∑ j, C.e j) * C.e i := congrArg (· * C.e i) C.sum_eq.symm
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact (C.projection i).isIdempotentElem.eq
      · exact fun j _ hji => C.orthogonal hji

/-- Refine each coarse projection separately, retaining the parent in the index. -/
def Cut.flatten {p : A} (C : Cut A p) (Q : ∀ i : C.I, Cut A (C.e i)) : Cut A p where
  I := Σ i : C.I, (Q i).I
  e ij := (Q ij.1).e ij.2
  projection ij := (Q ij.1).projection ij.2
  orthogonal := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hne
    change (Q i).e j * (Q k).e l = 0
    by_cases hik : i = k
    · subst k
      exact (Q i).orthogonal (fun hjl => hne (congrArg (Sigma.mk i) hjl))
    · calc
        _ = ((Q i).e j * C.e i) * (C.e k * (Q k).e l) := by
          rw [(Q i).mul_parent_eq, (Q k).parent_mul_eq]
        _ = (Q i).e j * (C.e i * C.e k) * (Q k).e l := by simp only [mul_assoc]
        _ = _ := by rw [C.orthogonal hik, mul_zero, zero_mul]
  sum_eq := by
    calc
      _ = ∑ i : C.I, ∑ j : (Q i).I, (Q i).e j :=
        Fintype.sum_sigma' (fun i j => (Q i).e j)
      _ = p := by simp only [Cut.sum_eq]

/-- Each fine projection is supported by one specified coarse projection. -/
def Refines (F C : Partition A) : Prop :=
  ∃ parent : F.I → C.I, ∀ j, F.e j * C.e (parent j) = F.e j

theorem Refines.refl (C : Partition A) : Refines C C :=
  ⟨id, fun j => (C.projection j).isIdempotentElem.eq⟩

theorem Refines.trans {F C B : Partition A} (hFC : Refines F C) (hCB : Refines C B) :
    Refines F B := by
  obtain ⟨f, hf⟩ := hFC
  obtain ⟨g, hg⟩ := hCB
  refine ⟨g ∘ f, fun j => ?_⟩
  calc
    F.e j * B.e (g (f j)) = (F.e j * C.e (f j)) * B.e (g (f j)) := by rw [hf]
    _ = F.e j * (C.e (f j) * B.e (g (f j))) := mul_assoc _ _ _
    _ = F.e j := by rw [hg, hf]

theorem flatten_refines (C : Partition A) (Q : ∀ i : C.I, Cut A (C.e i)) :
    Refines (C.flatten Q) C :=
  ⟨Sigma.fst, fun ij => (Q ij.1).mul_parent_eq ij.2⟩

/-- The support formulation of refinement implies the usual exact
coarse projection identity on each fiber. -/
theorem sum_fiber_eq_coarse (F C : Partition A) (parent : F.I → C.I)
    (hparent : ∀ j, F.e j * C.e (parent j) = F.e j) (i : C.I) :
    letI := Classical.decEq C.I
    ∑ j ∈ Finset.univ.filter (fun j => parent j = i), F.e j = C.e i := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ j, F.e j * C.e i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : parent j = i
      · rw [ite_eq_left h, ← h, hparent]
      · rw [ite_eq_right h]
        calc
          0 = F.e j * (C.e (parent j) * C.e i) := by rw [C.orthogonal h, mul_zero]
          _ = _ := by rw [← mul_assoc, hparent]
    _ = _ := by rw [← Finset.sum_mul, F.sum_eq, one_mul]

section Energy

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def block (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (p : A) : 𝓑(K) :=
  L p * R (op p)

def Cut.diagonal {p : A} (C : Cut A p) (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) :
    𝓑(K) :=
  ∑ i, block L R (C.e i)

def Cut.energy {p : A} (C : Cut A p) (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (x : K) : ℝ :=
  ‖C.diagonal L R x‖ ^ 2

theorem Cut.energy_nonneg {p : A} (C : Cut A p) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (x : K) :
    0 ≤ C.energy L R x := sq_nonneg _

private theorem projection_op {p : A} (hp : IsStarProjection p) : IsStarProjection (op p) :=
  ⟨congrArg op hp.isIdempotentElem.eq, congrArg op hp.isSelfAdjoint.star_eq⟩

theorem Cut.block_orthogonal {p : A} (C : Cut A p) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b)) :
    OrthogonalProjectionsOn Finset.univ (fun i => block L R (C.e i)) := by
  have hL : OrthogonalProjectionsOn Finset.univ (fun i => L (C.e i)) := by
    refine ⟨fun i _ => (C.projection i).map L, ?_⟩
    intro i _ j _ hij
    rw [← map_mul, C.orthogonal hij, map_zero]
  have hR : OrthogonalProjectionsOn Finset.univ (fun i => R (op (C.e i))) := by
    refine ⟨fun i _ => (projection_op (C.projection i)).map R, ?_⟩
    intro i _ j _ hij
    rw [← map_mul, ← op_mul, C.orthogonal hij.symm, op_zero, map_zero]
  exact diagonal_orthogonal_projections hL hR (fun _ _ _ _ => hcomm _ _)

theorem Cut.energy_eq_sum {p : A} (C : Cut A p) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b)) (x : K) :
    C.energy L R x = ∑ i, ‖block L R (C.e i) x‖ ^ 2 :=
  (C.block_orthogonal L R hcomm).norm_sq_sum_apply x

theorem Cut.block_mul_parent {p : A} (C : Cut A p) (L : A →⋆ₐ[ℂ] 𝓑(K))
    (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b)) (i : C.I) :
    block L R (C.e i) * block L R p = block L R (C.e i) := by
  apply joint_block_mul_coarse _ _ (hcomm _ _)
  · rw [← map_mul, C.mul_parent_eq]
  · rw [← map_mul, ← op_mul, C.parent_mul_eq]

/-- The sum of local energy contractions is a contraction of the
global diagonal energy with the identical factor. -/
theorem Cut.energy_flatten_le {p : A} (C : Cut A p) (Q : ∀ i : C.I, Cut A (C.e i))
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b))
    (x : K) (r : ℝ)
    (hlocal : ∀ i, (Q i).energy L R (block L R (C.e i) x) ≤ r * ‖block L R (C.e i) x‖ ^ 2) :
    (C.flatten Q).energy L R x ≤ r * C.energy L R x := by
  rw [(C.flatten Q).energy_eq_sum L R hcomm, C.energy_eq_sum L R hcomm]
  change ∑ ij : (Σ i : C.I, (Q i).I), ‖block L R ((Q ij.1).e ij.2) x‖ ^ 2 ≤ _
  rw [Fintype.sum_sigma' (fun i j => ‖block L R ((Q i).e j) x‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : ∑ j, ‖block L R ((Q i).e j) x‖ ^ 2 = (Q i).energy L R (block L R (C.e i) x) := by
    rw [(Q i).energy_eq_sum L R hcomm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖block L R ((Q i).e j) x‖ ^ 2 =
      ‖(block L R ((Q i).e j) * block L R (C.e i)) x‖ ^ 2
    rw [(Q i).block_mul_parent L R hcomm]
  rw [he]
  exact hlocal i

theorem exists_refinement_with_energy_le (C : Partition A)
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b))
    (x : K) (r : ℝ)
    (hlocal : ∀ i, ∃ Q : Cut A (C.e i),
      Q.energy L R (block L R (C.e i) x) ≤ r * ‖block L R (C.e i) x‖ ^ 2) :
    ∃ F : Partition A, Refines F C ∧ F.energy L R x ≤ r * C.energy L R x := by
  let Q := fun i => Classical.choose (hlocal i)
  exact ⟨C.flatten Q, flatten_refines C Q,
    C.energy_flatten_le Q L R hcomm x r (fun i => Classical.choose_spec (hlocal i))⟩

/-- The hypothesis required for repeated pinching is a local contraction
on every corner of every refinement of the original fixed partition (with
the coarse diagonal vector at that stage). -/
def HasLocalContractions (B : Partition A)
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (x : K) (r : ℝ) : Prop :=
  ∀ C : Partition A, Refines C B → ∀ i : C.I, ∃ Q : Cut A (C.e i),
    Q.energy L R (block L R (C.e i) x) ≤ r * ‖block L R (C.e i) x‖ ^ 2

/-- Iteration retains the original refinement relation at all stages. -/
theorem exists_refining_sequence (B : Partition A)
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b))
    (x : K) (r : ℝ) (hr : 0 ≤ r) (hlocal : HasLocalContractions B L R x r) :
    ∃ C : ℕ → Partition A, C 0 = B ∧
      (∀ n, Refines (C (n + 1)) (C n)) ∧
      (∀ n, Refines (C n) B) ∧
      (∀ n, (C n).energy L R x ≤ r ^ n * B.energy L R x) := by
  let T := {C : Partition A // Refines C B}
  have hnext (c : T) : ∃ d : T, Refines d.val c.val ∧
      d.val.energy L R x ≤ r * c.val.energy L R x := by
    obtain ⟨F, hF, henergy⟩ :=
      exists_refinement_with_energy_le c.val L R hcomm x r (hlocal c.val c.property)
    exact ⟨⟨F, hF.trans c.property⟩, hF, henergy⟩
  let next := fun c : T => Classical.choose (hnext c)
  let c₀ : T := ⟨B, Refines.refl B⟩
  let c : ℕ → T := Nat.rec c₀ (fun _ d => next d)
  have hsucc (n : ℕ) : c (n + 1) = next (c n) := rfl
  refine ⟨fun n => (c n).val, rfl, ?_, fun n => (c n).property, ?_⟩
  · intro n
    change Refines (c (n + 1)).val (c n).val
    rw [hsucc]
    exact (Classical.choose_spec (hnext (c n))).1
  · intro n
    induction n with
    | zero => simp only [c, c₀, Nat.rec_zero, pow_zero, one_mul, le_refl]
    | succ n ih =>
      calc
        (c (n + 1)).val.energy L R x ≤ r * (c n).val.energy L R x := by
          rw [hsucc]
          exact (Classical.choose_spec (hnext (c n))).2
        _ ≤ r * (r ^ n * B.energy L R x) := mul_le_mul_of_nonneg_left ih hr
        _ = _ := by rw [pow_succ', mul_assoc]

/-- A uniform positive squared-energy floor on all refinements of one
fixed partition is incompatible with local strict contraction. -/
theorem not_uniform_positive_floor (B : Partition A)
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b))
    (x : K) {r δ : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hδ : 0 < δ)
    (hlocal : HasLocalContractions B L R x r) :
    ¬ ∀ C : Partition A, Refines C B → δ ≤ C.energy L R x := by
  intro hfloor
  obtain ⟨C, -, -, hCB, hc⟩ := exists_refining_sequence B L R hcomm x r hr hlocal
  have hh : 0 < B.energy L R x + 1 := add_pos_of_nonneg_of_pos (B.energy_nonneg L R x) zero_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hh) hr₁
  have hlt : r ^ n * B.energy L R x < δ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr _)).trans_lt
      ((lt_div_iff₀ hh).mp hn)
  exact (not_le_of_gt ((hc n).trans_lt hlt)) (hfloor (C n) (hCB n))

/-- The specific uniform norm floor used by the finite-branch argument. -/
theorem not_uniform_positive_norm_floor (B : Partition A)
    (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K)) (hcomm : ∀ a b, Commute (L a) (R b))
    (x : K) {δ : ℝ} (hδ : 0 < δ)
    (hlocal : HasLocalContractions B L R x (15 / 16)) :
    ¬ ∀ C : Partition A, Refines C B → δ ≤ ‖C.diagonal L R x‖ := by
  intro h
  apply not_uniform_positive_floor B L R hcomm x
    (by norm_num : 0 ≤ (15 / 16 : ℝ)) (by norm_num) (pow_pos hδ 2) hlocal
  intro C hCB
  exact (sq_le_sq₀ hδ.le (norm_nonneg _)).2 (h C hCB)

end Energy

section ConcreteCorner

attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

variable {H K J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- A concrete model of the corner supplies one local contraction.
The map `f` identifies the local unit with `p`; the isometry `E`
transports the local correspondence into the ambient correspondence,
intertwining the diagonal block actions. The given local vector `y`
maps to the coarse diagonal component. Constructing this model in an
application is not part of this lemma. -/
theorem concrete_corner_contracts (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    {p : A} (hp : IsStarProjection p) (S : VonNeumannAlgebra H)
    (f : S.toStarSubalgebra →⋆ₙₐ[ℂ] A) (hf : f 1 = p)
    (l : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(J)) (r : S.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(J))
    (hcomm : ∀ a b, Commute (l a) (r b))
    (hfixed : ∀ z : J, (∀ u : unitary S.toStarSubalgebra,
      l u z = r (op (u : S.toStarSubalgebra)) z) → z = 0)
    (E : J →ₗᵢ[ℂ] K)
    (hintertwine : ∀ a : S.toStarSubalgebra, ∀ v : J,
      block L R (f a) (E v) = E (block l r a v))
    (x : K) (y : J) (hy : E y = block L R p x) :
    ∃ Q : Cut A p, Q.energy L R (block L R p x) ≤ (15 / 16 : ℝ) * ‖block L R p x‖ ^ 2 := by
  by_cases hzero : y = 0
  · have hz : block L R p x = 0 := by rw [← hy, hzero, map_zero]
    exact ⟨Cut.trivial hp, by simp [hz, Cut.energy]⟩
  · obtain ⟨I, hI, d, -, hd⟩ :=
      Candidate2ConcretePinch.exists_concrete_pinch_contraction S l r hcomm hfixed hzero
    let : Fintype I := hI
    let Q : Cut A p := {
      I := I
      e i := f (d.proj i)
      projection i := (d.projection i).map f
      orthogonal := by
        intro i j hij
        rw [← map_mul, d.orthogonal hij, map_zero]
      sum_eq := by rw [← map_sum, d.sum_proj, hf] }
    have he : Q.diagonal L R (E y) =
        E (pinch Finset.univ (fun i => l (d.proj i)) (fun i => r (op (d.proj i))) y) := by
      change ((∑ i, block L R (f (d.proj i))) : 𝓑(K)) (E y) =
        E (((∑ i, block l r (d.proj i)) : 𝓑(J)) y)
      rw [sum_apply, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => hintertwine (d.proj i) y
    refine ⟨Q, ?_⟩
    rw [← hy, Cut.energy, he, E.norm_map, E.norm_map]
    exact hd

end ConcreteCorner

end Candidate2Refinement
