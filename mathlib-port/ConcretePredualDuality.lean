import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Duals of the finite vector-coefficient span of a concrete von Neumann algebra

An algebraic linear functional on this span which has a uniform bound on individual
coefficients is represented by evaluation at a member of the original algebra. The
proof uses Hilbert-space Riesz representation and the bicommutant identity. This is the
duality step in comparing a projective coefficient gauge with the ordinary dual norm.
-/

noncomputable section
open scoped InnerProductSpace

namespace ExpectationGap.ConcretePredualDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded linear functional `T ↦ ⟪y, T x⟫` on the concrete algebra. -/
def coefficient (M : VonNeumannAlgebra H) (x y : H) : M.toStarSubalgebra →L[ℂ] ℂ :=
  (innerSL ℂ y).comp ((ContinuousLinearMap.apply ℂ H x).comp
    ⟨M.toStarSubalgebra.subtype.toLinearMap, continuous_subtype_val⟩)

@[simp] theorem coefficient_apply (M : VonNeumannAlgebra H) (x y : H)
    (T : M.toStarSubalgebra) : coefficient M x y T = ⟪y, T.val x⟫_ℂ := rfl

/-- The algebraic span, with no continuity assumptions on its algebraic dual. -/
def coefficientSpan (M : VonNeumannAlgebra H) :
    Submodule ℂ (M.toStarSubalgebra →L[ℂ] ℂ) :=
  Submodule.span ℂ (Set.range fun (z : H × H) => coefficient M z.1 z.2)

/-- A single vector coefficient regarded as an element of the span. -/
def atom (M : VonNeumannAlgebra H) (x y : H) : coefficientSpan M :=
  ⟨coefficient M x y, Submodule.subset_span ⟨(x, y), rfl⟩⟩

@[simp] theorem atom_apply (M : VonNeumannAlgebra H) (x y : H) (T : M.toStarSubalgebra) :
    (atom M x y).val T = ⟪y, T.val x⟫_ℂ := rfl

@[simp] theorem atom_add_input (M : VonNeumannAlgebra H) (x z y : H) :
    atom M (x + z) y = atom M x y + atom M z y := by
  apply Subtype.ext
  ext T
  simp [inner_add_right]

@[simp] theorem atom_smul_input (M : VonNeumannAlgebra H) (c : ℂ) (x y : H) :
    atom M (c • x) y = c • atom M x y := by
  apply Subtype.ext
  ext T
  simp [inner_smul_right, smul_eq_mul]

@[simp] theorem atom_add_test (M : VonNeumannAlgebra H) (x y z : H) :
    atom M x (y + z) = atom M x y + atom M x z := by
  apply Subtype.ext
  ext T
  simp [inner_add_left]

@[simp] theorem atom_smul_test (M : VonNeumannAlgebra H) (c : ℂ) (x y : H) :
    atom M x (c • y) = (starRingEnd ℂ c) • atom M x y := by
  apply Subtype.ext
  ext T
  simp [inner_smul_left, smul_eq_mul]

theorem norm_coefficient_le (M : VonNeumannAlgebra H) (x y : H) :
    ‖coefficient M x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine (coefficient M x y).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro T
  rw [coefficient_apply]
  calc
    ‖⟪y, T.val x⟫_ℂ‖ ≤ ‖y‖ * ‖T.val x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖T.val‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.val.le_opNorm x) (norm_nonneg _)
    _ = ‖x‖ * ‖y‖ * ‖T‖ := by
      change _ = ‖x‖ * ‖y‖ * ‖T.val‖
      ac_rfl

/-- Moving a commutant operator between the two vectors does not change the
restricted coefficient. This is the relation used to descend Riesz representation
to the concrete algebra, not just to all of `B(H)`. -/
theorem atom_commutant (M : VonNeumannAlgebra H) (b : H →L[ℂ] H) (hb : b ∈ M.commutant)
    (x y : H) : atom M (b x) y = atom M x (b.adjoint y) := by
  apply Subtype.ext
  ext T
  have h : (T.val * b : H →L[ℂ] H) = b * T.val :=
    VonNeumannAlgebra.mem_commutant_iff.mp hb T.val T.property
  calc
    ⟪y, T.val (b x)⟫_ℂ = ⟪y, b (T.val x)⟫_ℂ := by
      rw [show T.val (b x) = b (T.val x) from DFunLike.congr_fun h x]
    _ = ⟪b.adjoint y, T.val x⟫_ℂ := (b.adjoint_inner_left (T.val x) y).symm

private def clmInInput (M : VonNeumannAlgebra H) (φ : coefficientSpan M →ₗ[ℂ] ℂ)
    (C : ℝ) (hφ : ∀ x y, ‖φ (atom M x y)‖ ≤ C * ‖x‖ * ‖y‖) (y : H) :
    H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => φ (atom M x y)
      map_add' := by intro x z; rw [atom_add_input, map_add]
      map_smul' := by intro c x; rw [atom_smul_input, map_smul]; rfl }
    (C * ‖y‖) (fun x => by
      change ‖φ (atom M x y)‖ ≤ _
      simpa only [mul_right_comm] using hφ x y)

private theorem norm_clmInInput_le (M : VonNeumannAlgebra H) (φ : coefficientSpan M →ₗ[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hφ : ∀ x y, ‖φ (atom M x y)‖ ≤ C * ‖x‖ * ‖y‖)
    (y : H) : ‖clmInInput M φ C hφ y‖ ≤ C * ‖y‖ :=
  (clmInInput M φ C hφ y).opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun x => by
    change ‖φ (atom M x y)‖ ≤ _
    simpa only [mul_right_comm] using hφ x y

private def sesquilinearFromAtoms (M : VonNeumannAlgebra H) (φ : coefficientSpan M →ₗ[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hφ : ∀ x y, ‖φ (atom M x y)‖ ≤ C * ‖x‖ * ‖y‖) :
    H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := clmInInput M φ C hφ
      map_add' := by
        intro y z
        ext x
        change φ (atom M x (y + z)) = φ (atom M x y) + φ (atom M x z)
        rw [atom_add_test, map_add]
      map_smul' := by
        intro c y
        ext x
        change φ (atom M x (c • y)) = (starRingEnd ℂ c) * φ (atom M x y)
        rw [atom_smul_test, map_smul, smul_eq_mul] }
    C (norm_clmInInput_le M φ C hC hφ)

/-- Every linear functional on the finite coefficient span that is bounded on
single atoms by `C * ‖x‖ * ‖y‖` is evaluation at an operator of norm at most `C`
belonging to the concrete von Neumann algebra. -/
theorem exists_evaluation_of_atom_bound (M : VonNeumannAlgebra H)
    (φ : coefficientSpan M →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x y, ‖φ (atom M x y)‖ ≤ C * ‖x‖ * ‖y‖) :
    ∃ T : M.toStarSubalgebra, ‖T‖ ≤ C ∧ ∀ f : coefficientSpan M, φ f = f.val T := by
  let B := sesquilinearFromAtoms M φ C hC hφ
  let T₀ := InnerProductSpace.continuousLinearMapOfBilin B
  have hrep (x y : H) : ⟪T₀ y, x⟫_ℂ = φ (atom M x y) :=
    InnerProductSpace.continuousLinearMapOfBilin_apply B y x
  have hnorm : ‖T₀‖ ≤ C := by
    refine T₀.opNorm_le_bound hC ?_
    intro y
    change ‖(InnerProductSpace.toDual ℂ H).symm (B y)‖ ≤ C * ‖y‖
    rw [LinearIsometryEquiv.norm_map]
    exact norm_clmInInput_le M φ C hC hφ y
  have hT : T₀ ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    ext y
    change b (T₀ y) = T₀ (b y)
    apply ext_inner_right ℂ
    intro x
    have hadj : b.adjoint ∈ M.commutant := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact star_mem hb
    calc
      ⟪b (T₀ y), x⟫_ℂ = ⟪T₀ y, b.adjoint x⟫_ℂ :=
        (b.adjoint_inner_right (T₀ y) x).symm
      _ = φ (atom M (b.adjoint x) y) := hrep _ _
      _ = φ (atom M x (b y)) := by
        rw [atom_commutant M b.adjoint hadj, ContinuousLinearMap.adjoint_adjoint]
      _ = ⟪T₀ (b y), x⟫_ℂ := (hrep _ _).symm
  have hadjT : T₀.adjoint ∈ M := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_mem hT
  let T : M.toStarSubalgebra := ⟨T₀.adjoint, hadjT⟩
  refine ⟨T, ?_, ?_⟩
  · change ‖T₀.adjoint‖ ≤ C
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T₀]
    exact hnorm
  · rintro ⟨f, hf⟩
    refine Submodule.span_induction (p := fun f h => φ ⟨f, h⟩ = f T) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      change φ (atom M x y) = ⟪y, T₀.adjoint x⟫_ℂ
      rw [T₀.adjoint_inner_right, hrep]
    · exact map_zero φ
    · intro f₁ f₂ hf₁ hf₂ h₁ h₂
      change φ ((⟨f₁, hf₁⟩ : coefficientSpan M) + ⟨f₂, hf₂⟩) = f₁ T + f₂ T
      rw [map_add, h₁, h₂]
    · intro c f hf h
      change φ (c • (⟨f, hf⟩ : coefficientSpan M)) = c • f T
      rw [map_smul, h]

private theorem exists_algebraic_dual_supporting_seminorm {E : Type*}
    [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) (f : E) :
    ∃ φ : E →ₗ[ℂ] ℂ, φ f = (p f : ℂ) ∧ ∀ x, ‖φ x‖ ≤ p x := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf], fun x => by simp [apply_nonneg]⟩
  let S : Submodule ℂ E := Submodule.span ℂ {f}
  let coord : S →ₗ[ℂ] ℂ := (LinearEquiv.coord ℂ E f hf).toLinearMap
  let χ : S →ₗ[ℂ] ℂ := (p f : ℂ) • coord
  have hχ (x : S) : ‖χ x‖ ≤ p x.val := by
    have hx : coord x • f = x.val := LinearEquiv.coord_apply_smul ℂ E f hf x
    change ‖(p f : ℂ) * coord x‖ ≤ p x.val
    rw [← hx, map_smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg p f)]
    exact le_of_eq (mul_comm _ _)
  obtain ⟨φ, hφ, hφ_bound⟩ := Module.Dual.exists_extension_of_le_seminorm S χ hχ
  refine ⟨φ, ?_, hφ_bound⟩
  let fs : S := ⟨f, Submodule.mem_span_singleton_self f⟩
  change φ fs.val = _
  rw [hφ fs]
  change (p f : ℂ) * coord fs = _
  rw [show coord fs = 1 from LinearEquiv.coord_self ℂ E f hf, mul_one]

/-- A seminorm whose bound on each elementary vector coefficient is the natural
product of vector norms cannot exceed the inherited operator norm. This is the
Hahn–Banach step for the projective decomposition gauge. -/
theorem seminorm_le_norm_of_atom_bound (M : VonNeumannAlgebra H)
    (p : Seminorm ℂ (coefficientSpan M))
    (hp : ∀ x y, p (atom M x y) ≤ ‖x‖ * ‖y‖) (f : coefficientSpan M) :
    p f ≤ ‖f.val‖ := by
  obtain ⟨φ, hvalue, hφ_bound⟩ := exists_algebraic_dual_supporting_seminorm p f
  have ha (x y : H) : ‖φ (atom M x y)‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    simpa only [one_mul] using (hφ_bound _).trans (hp x y)
  obtain ⟨T, hT, heval⟩ := exists_evaluation_of_atom_bound M φ zero_le_one ha
  calc
    p f = ‖φ f‖ := by rw [hvalue, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg p f)]
    _ = ‖f.val T‖ := by rw [heval]
    _ ≤ ‖f.val‖ * ‖T‖ := f.val.le_opNorm T
    _ ≤ ‖f.val‖ := by simpa using mul_le_mul_of_nonneg_left hT (norm_nonneg f.val)

/-! ## Exact finite coefficient cost -/

private def atomSum (M : VonNeumannAlgebra H) (L : List (H × H)) : coefficientSpan M :=
  (L.map fun z => atom M z.1 z.2).sum

private def atomCost (L : List (H × H)) : ℝ :=
  (L.map fun z => ‖z.1‖ * ‖z.2‖).sum

private theorem atomSum_append (M : VonNeumannAlgebra H) (L K : List (H × H)) :
    atomSum M (L ++ K) = atomSum M L + atomSum M K := by
  simp only [atomSum, List.map_append, List.sum_append]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem atomCost_append (L K : List (H × H)) :
    atomCost (L ++ K) = atomCost L + atomCost K := by
  simp only [atomCost, List.map_append, List.sum_append]

private def rescaleList (c : ℂ) (L : List (H × H)) : List (H × H) :=
  L.map fun z => (c • z.1, z.2)

private theorem atomSum_smul (M : VonNeumannAlgebra H) (c : ℂ) (L : List (H × H)) :
    atomSum M (rescaleList c L) = c • atomSum M L := by
  induction L with
  | nil => simp [rescaleList, atomSum]
  | cons z L ih =>
    change atom M (c • z.1) z.2 + atomSum M (rescaleList c L) =
      c • (atom M z.1 z.2 + atomSum M L)
    rw [atom_smul_input, ih, smul_add]

omit [CompleteSpace H] in
private theorem atomCost_smul (c : ℂ) (L : List (H × H)) :
    atomCost (rescaleList c L) = ‖c‖ * atomCost L := by
  induction L with
  | nil => simp [rescaleList, atomCost]
  | cons z L ih =>
    change ‖c • z.1‖ * ‖z.2‖ + atomCost (rescaleList c L) =
      ‖c‖ * (‖z.1‖ * ‖z.2‖ + atomCost L)
    rw [norm_smul, ih, mul_add, mul_assoc]

private theorem norm_atomSum_le_cost (M : VonNeumannAlgebra H) (L : List (H × H)) :
    ‖(atomSum M L).val‖ ≤ atomCost L := by
  induction L with
  | nil =>
    change ‖(0 : M.toStarSubalgebra →L[ℂ] ℂ)‖ ≤ 0
    rw [ContinuousLinearMap.opNorm_zero]
  | cons z L ih =>
    change ‖coefficient M z.1 z.2 + (atomSum M L).val‖ ≤ ‖z.1‖ * ‖z.2‖ + atomCost L
    calc
      _ ≤ ‖coefficient M z.1 z.2‖ + ‖(atomSum M L).val‖ :=
        norm_add_le (coefficient M z.1 z.2) (atomSum M L).val
      _ ≤ _ := add_le_add (norm_coefficient_le M z.1 z.2) ih

private theorem exists_atomSum (M : VonNeumannAlgebra H) (f : coefficientSpan M) :
    ∃ L : List (H × H), atomSum M L = f := by
  obtain ⟨f, hf⟩ := f
  refine Submodule.span_induction (p := fun f h => ∃ L, atomSum M L = ⟨f, h⟩) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨[(x, y)], by simp [atomSum, atom]⟩
  · exact ⟨[], rfl⟩
  · rintro f g hf hg ⟨L, hL⟩ ⟨K, hK⟩
    use L ++ K
    change atomSum M (L ++ K) = (⟨f, hf⟩ : coefficientSpan M) + ⟨g, hg⟩
    rw [atomSum_append, hL, hK]
  · rintro c f hf ⟨L, hL⟩
    use rescaleList c L
    change atomSum M (rescaleList c L) = c • (⟨f, hf⟩ : coefficientSpan M)
    rw [atomSum_smul, hL]

private abbrev Decomposition (M : VonNeumannAlgebra H) (f : coefficientSpan M) :=
  {L : List (H × H) // atomSum M L = f}

private instance (M : VonNeumannAlgebra H) (f : coefficientSpan M) :
    Nonempty (Decomposition M f) :=
  let ⟨L, hL⟩ := exists_atomSum M f
  ⟨⟨L, hL⟩⟩

private theorem cost_bddBelow (M : VonNeumannAlgebra H) (f : coefficientSpan M) :
    BddBelow (Set.range fun d : Decomposition M f => atomCost d.val) := by
  use ‖f.val‖
  rintro _ ⟨d, rfl⟩
  simpa only [d.property] using norm_atomSum_le_cost M d.val

private def coefficientGauge (M : VonNeumannAlgebra H) (f : coefficientSpan M) : ℝ :=
  ⨅ d : Decomposition M f, atomCost d.val

private theorem norm_le_gauge (M : VonNeumannAlgebra H) (f : coefficientSpan M) :
    ‖f.val‖ ≤ coefficientGauge M f :=
  le_ciInf fun d => by simpa only [d.property] using norm_atomSum_le_cost M d.val

private theorem gauge_le_cost (M : VonNeumannAlgebra H) {f : coefficientSpan M}
    {L : List (H × H)} (hL : atomSum M L = f) : coefficientGauge M f ≤ atomCost L :=
  ciInf_le (cost_bddBelow M f) (⟨L, hL⟩ : Decomposition M f)

private def coefficientSeminorm (M : VonNeumannAlgebra H) : Seminorm ℂ (coefficientSpan M) :=
  Seminorm.ofSMulLE (coefficientGauge M)
    (by
      apply le_antisymm (gauge_le_cost M (f := 0) (L := []) rfl)
      exact (norm_nonneg (0 : M.toStarSubalgebra →L[ℂ] ℂ)).trans (norm_le_gauge M 0))
    (by
      intro f g
      refine le_ciInf_add_ciInf (fun (L : Decomposition M f) (K : Decomposition M g) => ?_)
      have h : atomSum M (L.val ++ K.val) = f + g := by rw [atomSum_append, L.property, K.property]
      simpa only [atomCost_append] using gauge_le_cost M h)
    (by
      intro c f
      change coefficientGauge M (c • f) ≤ ‖c‖ * ⨅ L : Decomposition M f, atomCost L.val
      rw [Real.mul_iInf_of_nonneg (norm_nonneg _)]
      refine le_ciInf fun L => ?_
      have h : atomSum M (rescaleList c L.val) = c • f := by rw [atomSum_smul, L.property]
      simpa only [atomCost_smul] using gauge_le_cost M h)

private theorem gauge_eq_norm (M : VonNeumannAlgebra H) (f : coefficientSpan M) :
    coefficientGauge M f = ‖f.val‖ := by
  refine le_antisymm (seminorm_le_norm_of_atom_bound M (coefficientSeminorm M) ?_ f)
    (norm_le_gauge M f)
  intro x y
  change coefficientGauge M (atom M x y) ≤ ‖x‖ * ‖y‖
  simpa only [atomCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    gauge_le_cost M (L := [(x, y)]) (by simp [atomSum])

/-- An algebraic linear combination of restricted vector coefficients admits an
unweighted finite vector-pair representation whose total product of vector
norms is arbitrarily close to its ordinary functional norm. -/
theorem exists_efficient_coefficient_list (M : VonNeumannAlgebra H) (f : coefficientSpan M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (H × H), (L.map fun z => coefficient M z.1 z.2).sum = f.val ∧
      (L.map fun z => ‖z.1‖ * ‖z.2‖).sum < ‖f.val‖ + ε := by
  have h : coefficientGauge M f < ‖f.val‖ + ε := by
    rw [gauge_eq_norm M f]
    exact lt_add_of_pos_right _ hε
  obtain ⟨L, hL⟩ := exists_lt_of_ciInf_lt h
  refine ⟨L.val, ?_, hL⟩
  have hval : (atomSum M L.val).val = f.val := congrArg Subtype.val L.property
  rw [← hval]
  induction L.val with
  | nil => rfl
  | cons z K ih =>
    change coefficient M z.1 z.2 + (K.map fun w => coefficient M w.1 w.2).sum =
      coefficient M z.1 z.2 + (atomSum M K).val
    rw [ih]

end ExpectationGap.ConcretePredualDuality
