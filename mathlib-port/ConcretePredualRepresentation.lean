import ConcretePredualDuality
import ConcreteVectorState
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact square-summable representation for limits of finite concrete coefficients

Near-optimal finite coefficient decompositions allow an absolutely summable
series of such functionals to be represented by a single pair of square-summable
vector sequences. We apply this to the telescoping increments of a geometric
norm approximation. No closedness of a putative predual is assumed.
-/

noncomputable section
open scoped InnerProductSpace Topology
open Filter

namespace ExpectationGap.ConcretePredualRepresentation

open ConcretePredualDuality ConcreteVectorState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def balanceScalar (x y : H) : ℝ :=
  Real.sqrt (‖x‖ * ‖y‖) / ‖x‖

private def balance (x y : H) : H :=
  (balanceScalar x y : ℂ) • x

omit [CompleteSpace H] in
private theorem norm_balance_sq (x y : H) : ‖balance x y‖ ^ 2 = ‖x‖ * ‖y‖ := by
  by_cases hx : ‖x‖ = 0
  · have hx₀ : x = 0 := norm_eq_zero.mp hx
    simp [balance, hx₀]
  rw [balance, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ balanceScalar x y from div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    balanceScalar, div_mul_cancel₀ _ hx, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

omit [CompleteSpace H] in
private theorem balanced_inner_eq (T : H →L[ℂ] H) (x y : H) :
    ⟪balance y x, T (balance x y)⟫_ℂ = ⟪y, T x⟫_ℂ := by
  by_cases hx : ‖x‖ = 0
  · have hx₀ : x = 0 := norm_eq_zero.mp hx
    simp [balance, hx₀]
  by_cases hy : ‖y‖ = 0
  · have hy₀ : y = 0 := norm_eq_zero.mp hy
    simp [balance, hy₀]
  have hmul : balanceScalar y x * balanceScalar x y = 1 := by
    unfold balanceScalar
    rw [mul_comm ‖y‖ ‖x‖, div_mul_div_comm, ← pow_two,
      Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm ‖y‖ ‖x‖,
      div_self (mul_ne_zero hx hy)]
  rw [balance, balance, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul]

private theorem list_sum_eq_fin {α E : Type*} [AddCommMonoid E] (L : List α) (F : α → E) :
    (L.map F).sum = ∑ i : Fin L.length, F (L.get i) := by
  conv_lhs => rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem map_extend_zero {I α β : Type*} [Zero α] [Zero β] {g : I → ℕ}
    (hg : Function.Injective g) (u : I → α) (F : α → β) (hF : F 0 = 0) :
    (fun n => F (Function.extend g u 0 n)) = Function.extend g (F ∘ u) 0 := by
  classical
  funext n
  by_cases hn : ∃ i, g i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [hg.extend_apply, hg.extend_apply, Function.comp_apply]
  · rw [@Function.extend_apply' I ℕ α g u 0 n hn,
      @Function.extend_apply' I ℕ β g (F ∘ u) 0 n hn]
    exact hF

/-- Any absolutely summable series of finite restricted vector-coefficient
functionals is a single square-summable coefficient pair, with exact equality
on all operators, not just on norm bounded parts of the concrete algebra. -/
theorem exists_squareSummable_of_summable_blocks (M : VonNeumannAlgebra H)
    (G : ℕ → coefficientSpan M) (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hG : Summable (fun n => ‖(G n).val‖)) (hf : HasSum (fun n => (G n).val) f) :
    ∃ x y : SquareSummableVectors H, ∀ T : WOTCarrier M,
      f (wotToNorm M T) = ultraweakCoeff M x y T := by
  classical
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose L hL hbudget using fun n : ℕ =>
    exists_efficient_coefficient_list M (G n) (show 0 < (1 / 2 : ℝ) ^ n by positivity)
  let I := Σ n : ℕ, Fin (L n).length
  let pair (i : I) : H × H := (L i.1).get i.2
  let cost (i : I) : ℝ := ‖(pair i).1‖ * ‖(pair i).2‖
  have hcost : Summable cost := by
    refine (summable_sigma_of_nonneg (f := cost) (fun i =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le
      (f := fun n => ‖(G n).val‖ + (1 / 2 : ℝ) ^ n)
      (fun n => tsum_nonneg (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
      (hG.add hgeom)
    intro n
    rw [tsum_fintype]
    change ∑ i : Fin (L n).length, ‖((L n).get i).1‖ * ‖((L n).get i).2‖ ≤ _
    rw [← list_sum_eq_fin (L n) (fun z => ‖z.1‖ * ‖z.2‖)]
    exact (hbudget n).le
  let u (i : I) : H × H :=
    (balance (pair i).1 (pair i).2, balance (pair i).2 (pair i).1)
  let g : I → ℕ := Encodable.encode
  have hg : Function.Injective g := Encodable.encode_injective
  let seq : ℕ → H × H := Function.extend g u 0
  let x (n : ℕ) := (seq n).1
  let y (n : ℕ) := (seq n).2
  have hx : Summable (fun n => ‖x n‖ ^ 2) := by
    have heq : (fun i : I => ‖(u i).1‖ ^ 2) = cost :=
      funext fun i => norm_balance_sq _ _
    change Summable (fun n => ‖(Function.extend g u 0 n).1‖ ^ 2)
    rw [map_extend_zero hg u (fun z => ‖z.1‖ ^ 2) (by simp)]
    apply (summable_extend_zero hg).2
    change Summable (fun i : I => ‖(u i).1‖ ^ 2)
    rw [heq]
    exact hcost
  have hy : Summable (fun n => ‖y n‖ ^ 2) := by
    have heq : (fun i : I => ‖(u i).2‖ ^ 2) = cost :=
      funext fun i => (norm_balance_sq _ _).trans (mul_comm _ _)
    change Summable (fun n => ‖(Function.extend g u 0 n).2‖ ^ 2)
    rw [map_extend_zero hg u (fun z => ‖z.2‖ ^ 2) (by simp)]
    apply (summable_extend_zero hg).2
    change Summable (fun i : I => ‖(u i).2‖ ^ 2)
    rw [heq]
    exact hcost
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
  intro T
  let A := wotToNorm M T
  let δ (i : I) := coefficient M (pair i).1 (pair i).2 A
  have hδ : Summable δ := by
    apply Summable.of_norm_bounded (hcost.mul_right ‖A‖)
    intro i
    exact ((coefficient M (pair i).1 (pair i).2).le_opNorm A).trans
      (mul_le_mul_of_nonneg_right (norm_coefficient_le M _ _) (norm_nonneg A))
  have hfiber (n : ℕ) : (∑' j : Fin (L n).length, δ ⟨n, j⟩) = (G n).val A := by
    rw [tsum_fintype]
    change ∑ j : Fin (L n).length,
      coefficient M ((L n).get j).1 ((L n).get j).2 A = (G n).val A
    rw [← list_sum_eq_fin (L n) (fun z => coefficient M z.1 z.2 A)]
    let ev := ContinuousLinearMap.apply ℂ ℂ A
    change ((L n).map (ev ∘ fun z => coefficient M z.1 z.2)).sum = ev (G n).val
    rw [← List.map_map, ← map_list_sum, hL]
  have hsum := (ContinuousLinearMap.apply ℂ ℂ A).hasSum hf
  have htotal : ∑' i, δ i = f A := by
    rw [hδ.tsum_sigma]
    simp_rw [hfiber]
    exact hsum.tsum_eq
  unfold ultraweakCoeff
  change f A = ∑' n, ⟪(Function.extend g u 0 n).2, A.val (Function.extend g u 0 n).1⟫_ℂ
  rw [map_extend_zero hg u (fun z => ⟪z.2, A.val z.1⟫_ℂ) (by simp), tsum_extend_zero hg]
  convert htotal.symm using 1
  apply tsum_congr
  intro i
  exact balanced_inner_eq A.val (pair i).1 (pair i).2

/-- A functional in the norm closure of the finite coefficient span is exactly
one square-summable coefficient pair. The increments of geometric norm
approximations have summable norms, even when the original approximants do not. -/
theorem exists_squareSummable_of_mem_closure (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : f ∈ closure (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ))) :
    ∃ x y : SquareSummableVectors H, ∀ T : WOTCarrier M,
      f (wotToNorm M T) = ultraweakCoeff M x y T := by
  let δ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose g hg hgdist using fun n : ℕ => (Metric.mem_closure_iff.mp hf) (δ n) (hδpos n)
  let G (n : ℕ) : coefficientSpan M := ⟨g n, hg n⟩
  have hnear (n : ℕ) : dist (G n).val f < δ n := by
    rw [dist_comm]
    exact hgdist n
  have hlim : Tendsto (fun n => (G n).val) atTop (𝓝 f) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hnear n).le) ?_)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  let d (n : ℕ) := (G (n + 1)).val - (G n).val
  have hns : Summable (fun n => ‖d n‖) := by
    have ht : Summable (fun n => δ (n + 1)) := (summable_nat_add_iff 1).mpr hδ
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ht.add hδ)
    intro n
    change ‖(G (n + 1)).val - (G n).val‖ ≤ δ (n + 1) + δ n
    rw [← sub_sub_sub_cancel_right (G (n + 1)).val (G n).val f]
    exact (norm_sub_le _ _).trans (add_le_add
      (by simpa only [dist_eq_norm] using (hnear (n + 1)).le)
      (by simpa only [dist_eq_norm] using (hnear n).le))
  have hsum : HasSum d (f - (G 0).val) := by
    have h := hns.of_norm.hasSum
    have hlim₁ := h.tendsto_sum_nat
    change Tendsto (fun n => ∑ i ∈ Finset.range n, ((G (i + 1)).val - (G i).val))
      atTop (𝓝 (∑' n, d n)) at hlim₁
    have hpartial : (fun n => ∑ i ∈ Finset.range n, ((G (i + 1)).val - (G i).val)) =
        (fun n => (G n).val - (G 0).val) :=
      funext fun n => Finset.sum_range_sub (fun i => (G i).val) n
    rw [hpartial] at hlim₁
    have he := tendsto_nhds_unique hlim₁ (hlim.sub_const (G 0).val)
    rwa [he] at h
  let Inc : ℕ → coefficientSpan M
    | 0 => G 0
    | n + 1 => G (n + 1) - G n
  have his : Summable (fun n => ‖(Inc n).val‖) :=
    (summable_nat_add_iff 1).mp hns
  have hfull : HasSum (fun n => (Inc n).val) f := by
    have hi := (hasSum_nat_add_iff (f := fun n => (Inc n).val) 1).mp hsum
    simpa only [Finset.sum_range_one, Inc, sub_add_cancel] using hi
  exact exists_squareSummable_of_summable_blocks M Inc f his hfull

/-- The norm closure of the finite coefficient span consists of concrete
ultraweakly continuous functionals. This uses an exact coefficient
representation rather than uniform convergence in the ultraweak topology. -/
theorem continuous_ultraweak_of_mem_coefficientSpan_closure (M : VonNeumannAlgebra H)
    (f : M.toStarSubalgebra →L[ℂ] ℂ)
    (hf : f ∈ closure (coefficientSpan M : Set (M.toStarSubalgebra →L[ℂ] ℂ))) :
    Continuous[ultraweakTopology M, inferInstance] (fun T : WOTCarrier M => f (wotToNorm M T)) := by
  obtain ⟨x, y, hxy⟩ := exists_squareSummable_of_mem_closure M f hf
  rw [show (fun T : WOTCarrier M => f (wotToNorm M T)) = ultraweakCoeff M x y from funext hxy]
  exact continuous_ultraweakCoeff M x y

end ExpectationGap.ConcretePredualRepresentation
