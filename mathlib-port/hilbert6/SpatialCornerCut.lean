import InducedNormalCorrespondence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# The diagonal support cut for spatial induction

The support is the joint range of the two diagonal projections on the
arbitrary-index Hilbert grid. A pair of commuting nonunital actions whose
units are those two projections becomes unital on this Hilbert subspace.
-/

noncomputable section

open scoped Classical InnerProductSpace ENNReal

namespace Candidate2SpatialCut

open Candidate2Induced

section Diagonal

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem norm_sq_family (x : Family I H) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ (2 : ℕ) := by
  simpa [Real.rpow_natCast] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem summable_norm_sq (x : Family I H) : Summable fun i => ‖x i‖ ^ (2 : ℕ) := by
  simpa [Real.rpow_natCast] using (memℓp_gen_iff (p := 2) (by norm_num)).mp x.property

/-- The diagonal of an arbitrary family of contractive operators, not
only the diagonal of copies of a fixed operator. -/
def varyingDiagonal (d : I → H →L[ℂ] H) (hd : ∀ i, ‖d i‖ ≤ 1) :
    Family I H →L[ℂ] Family I H := by
  have hb (x : Family I H) (i : I) : ‖d i (x i)‖ ^ 2 ≤ ‖x i‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((d i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hd i))
  have hs (x : Family I H) : Summable fun i => ‖d i (x i)‖ ^ (2 : ℕ) :=
    (summable_norm_sq x).of_norm_bounded (fun i => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb x i)
  let F : Family I H →ₗ[ℂ] Family I H :=
    { toFun := fun x => ⟨fun i => d i (x i), (memℓp_gen_iff (p := 2) (by norm_num)).mpr
        (by simpa [Real.rpow_natCast] using hs x)⟩
      map_add' := fun x y => by ext i; exact map_add (d i) _ _
      map_smul' := fun c x => by ext i; exact map_smul (d i) _ _ }
  refine F.mkContinuous 1 fun x => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_family, norm_sq_family]
  exact (hs x).tsum_le_tsum (hb x) (summable_norm_sq x)

omit [CompleteSpace H] in
@[simp] theorem varyingDiagonal_apply (d : I → H →L[ℂ] H) (hd : ∀ i, ‖d i‖ ≤ 1)
    (x : Family I H) (i : I) :
    varyingDiagonal d hd x i = d i (x i) := rfl

/-- The diagonal of a family of orthogonal projections is itself an
orthogonal projection, with no cardinality assumption. -/
def diagonalProjection (d : I → H →L[ℂ] H) (hd : ∀ i, IsStarProjection (d i)) :
    Family I H →L[ℂ] Family I H :=
  varyingDiagonal d (fun i => (hd i).norm_le)

theorem isStarProjection_diagonalProjection
    (d : I → H →L[ℂ] H) (hd : ∀ i, IsStarProjection (d i)) :
    IsStarProjection (diagonalProjection d hd) := by
  constructor
  · show diagonalProjection d hd * diagonalProjection d hd = diagonalProjection d hd
    ext x i
    change d i (d i (x i)) = d i (x i)
    exact congrArg (fun T : H →L[ℂ] H => T (x i)) (hd i).isIdempotentElem.eq
  · show star (diagonalProjection d hd) = diagonalProjection d hd
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    change ⟪d i (x i),y i⟫_ℂ = ⟪x i,d i (y i)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hd i).isSelfAdjoint.star_eq]

theorem diagonalProjection_block (d : I → H →L[ℂ] H)
    (hd : ∀ i, IsStarProjection (d i)) (i j : I) :
    block (diagonalProjection d hd) i j = if i = j then d i else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change d i (lp.single (E := fun _ : I => H) 2 j x i) = _
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- Diagonal matrix entries identify the entire bounded operator, since
the finite-support vectors are dense. -/
theorem eq_diagonalProjection_of_blocks
    (T : Family I H →L[ℂ] Family I H) (d : I → H →L[ℂ] H)
    (hd : ∀ i, IsStarProjection (d i))
    (h : ∀ i j, block T i j = if i = j then d i else 0) :
    T = diagonalProjection d hd := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro j
  apply ContinuousLinearMap.ext
  intro x
  ext i
  exact congrArg (fun V : H →L[ℂ] H => V x)
    ((h i j).trans (diagonalProjection_block d hd i j).symm)

end Diagonal

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Hilbert space of vectors fixed by the support projection.
Completeness follows because it is the kernel of a bounded operator. -/
abbrev SupportSubspace (P : E →L[ℂ] E) : Submodule ℂ E := ((1 : E →L[ℂ] E) - P).ker

omit [CompleteSpace E] in
theorem mem_supportSubspace {P : E →L[ℂ] E} {x : E} :
    x ∈ SupportSubspace P ↔ P x = x := by
  change x - P x = 0 ↔ P x = x
  rw [sub_eq_zero, eq_comm]

omit [CompleteSpace E] in
private theorem maps_supportSubspace {P T : E →L[ℂ] E} (h : Commute P T) :
    ∀ x ∈ SupportSubspace P, T x ∈ SupportSubspace P := by
  intro x hx
  rw [mem_supportSubspace] at hx ⊢
  have he := congrArg (fun A : E →L[ℂ] E => A x) h.eq
  change P (T x) = T (P x) at he
  rw [he, hx]

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

/-- A nonunital action restricts to a unital action on a support where its
unit acts identically, provided the support commutes with the action. -/
def restrictAction (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (P : E →L[ℂ] E)
    (hc : ∀ a, Commute P (f a)) (hunit : f 1 * P = P) :
    A →⋆ₐ[ℂ] (SupportSubspace P →L[ℂ] SupportSubspace P) where
  toFun a := (f a).restrict (maps_supportSubspace (hc a))
  map_one' := by
    ext x
    change f 1 x.val = x.val
    have hx := mem_supportSubspace.mp x.property
    have he := congrArg (fun T : E →L[ℂ] E => T x.val) hunit
    change f 1 (P x.val) = P x.val at he
    rwa [hx] at he
  map_mul' a b := by
    ext x
    change f (a * b) x.val = f a (f b x.val)
    rw [map_mul]
    rfl
  map_zero' := by
    ext x
    change f 0 x.val = 0
    rw [map_zero, zero_apply]
  map_add' a b := by
    ext x
    change f (a + b) x.val = f a x.val + f b x.val
    rw [map_add]
    rfl
  commutes' c := by
    ext x
    change f (algebraMap ℂ A c) x.val = c • x.val
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    have hx := mem_supportSubspace.mp x.property
    have he := congrArg (fun T : E →L[ℂ] E => T x.val) hunit
    change f 1 (P x.val) = P x.val at he
    rw [hx] at he
    exact congrArg (c • ·) he
  map_star' a := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪(x : E), f (star a) (y : E)⟫_ℂ = ⟪f a (x : E), (y : E)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

@[simp] theorem restrictAction_coe_apply
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (P : E →L[ℂ] E)
    (hc : ∀ a, Commute P (f a)) (hunit : f 1 * P = P)
    (a : A) (x : SupportSubspace P) :
    (restrictAction f P hc hunit a x : E) = f a x.val := rfl

theorem commute_restrictAction
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (P : E →L[ℂ] E)
    (hf : ∀ a, Commute P (f a)) (hg : ∀ b, Commute P (g b))
    (hf1 : f 1 * P = P) (hg1 : g 1 * P = P)
    (hfg : ∀ a b, Commute (f a) (g b)) (a : A) (b : B) :
    Commute (restrictAction f P hf hf1 a) (restrictAction g P hg hg1 b) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : E →L[ℂ] E => T x.val) (hfg a b).eq

end Restriction

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

private theorem action_unit_mul {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    (f : D →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (a : D) :
    f 1 * f a = f a := by rw [← map_mul, one_mul]

private theorem action_mul_unit {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    (f : D →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (a : D) :
    f a * f 1 = f a := by rw [← map_mul, mul_one]

private theorem action_unit_starProjection {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    (f : D →⋆ₙₐ[ℂ] (E →L[ℂ] E)) : IsStarProjection (f 1) := by
  constructor
  · exact action_unit_mul f 1
  · change star (f 1) = f 1
    rw [← map_star, star_one]

/-- The intersection of the two represented unit supports, as a projection. -/
def jointSupport (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E)) : E →L[ℂ] E :=
  f 1 * g 1

theorem isStarProjection_jointSupport
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) : IsStarProjection (jointSupport f g) :=
  (action_unit_starProjection f).mul (action_unit_starProjection g) (hfg 1 1)

private theorem commute_jointSupport_left
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) (a : A) : Commute (jointSupport f g) (f a) := by
  change Commute (f 1 * g 1) (f a)
  have hf : Commute (f 1) (f a) := (action_unit_mul f a).trans (action_mul_unit f a).symm
  exact hf.mul_left (hfg a 1).symm

private theorem commute_jointSupport_right
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) (b : B) : Commute (jointSupport f g) (g b) := by
  change Commute (f 1 * g 1) (g b)
  have hg : Commute (g 1) (g b) := (action_unit_mul g b).trans (action_mul_unit g b).symm
  exact (hfg 1 b).mul_left hg

private theorem left_unit_jointSupport
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E)) :
    f 1 * jointSupport f g = jointSupport f g := by
  change f 1 * (f 1 * g 1) = f 1 * g 1
  rw [← mul_assoc, action_unit_mul]

private theorem right_unit_jointSupport
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) :
    g 1 * jointSupport f g = jointSupport f g := by
  change g 1 * (f 1 * g 1) = f 1 * g 1
  rw [← mul_assoc, (hfg 1 1).symm.eq, mul_assoc, action_unit_mul]

/-- The actual unital left action after the joint support cut. -/
def jointLeft (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) :
    A →⋆ₐ[ℂ] (SupportSubspace (jointSupport f g) →L[ℂ] SupportSubspace (jointSupport f g)) :=
  restrictAction f _ (commute_jointSupport_left f g hfg) (left_unit_jointSupport f g)

/-- The actual unital right action after the joint support cut. Here (B)
can be the opposite algebra of the original right action. -/
def jointRight (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) :
    B →⋆ₐ[ℂ] (SupportSubspace (jointSupport f g) →L[ℂ] SupportSubspace (jointSupport f g)) :=
  restrictAction g _ (commute_jointSupport_right f g hfg) (right_unit_jointSupport f g hfg)

@[simp] theorem jointLeft_coe_apply
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) (a : A) (x : SupportSubspace (jointSupport f g)) :
    (jointLeft f g hfg a x : E) = f a x.val := rfl

@[simp] theorem jointRight_coe_apply
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) (b : B) (x : SupportSubspace (jointSupport f g)) :
    (jointRight f g hfg b x : E) = g b x.val := rfl

theorem commute_jointLeft_jointRight
    (f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (g : B →⋆ₙₐ[ℂ] (E →L[ℂ] E))
    (hfg : ∀ a b, Commute (f a) (g b)) (a : A) (b : B) :
    Commute (jointLeft f g hfg a) (jointRight f g hfg b) :=
  commute_restrictAction f g _ _ _ _ _ hfg a b

end Pair

section Grid

variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

/-- Amplify the nonunital left action to the grid. -/
def gridLeft (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H)) :
    A →⋆ₙₐ[ℂ] (Grid I J H →L[ℂ] Grid I J H) :=
  (onColumns (I := I) (J := J) (H := H)).toNonUnitalStarAlgHom.comp f

/-- Amplify the nonunital right action to the grid, using the opposite
algebra as the domain of the right action where appropriate. -/
def gridRight (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H)) :
    B →⋆ₙₐ[ℂ] (Grid I J H →L[ℂ] Grid I J H) :=
  (onRows (I := I) (J := J) (H := H)).toNonUnitalStarAlgHom.comp g

theorem commute_gridLeft_gridRight
    (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (h : ∀ a b i k j l, Commute (block (f a) i k) (block (g b) j l))
    (a : A) (b : B) : Commute (gridLeft (J := J) f a) (gridRight (I := I) g b) :=
  commute_onColumns_onRows (f a) (g b) (h a b)

private theorem onColumns_diagonal_anchor
    (d : I → H →L[ℂ] H) (hd : ∀ i, IsStarProjection (d i))
    (i : I) (j : J) (Ω : H) (hΩ : d i Ω = Ω) :
    onColumns (I := I) (J := J) (H := H) (diagonalProjection d hd) (anchor i j Ω) = anchor i j Ω := by
  ext ⟨k,l⟩
  change onColumns (I := I) (J := J) (H := H) (diagonalProjection d hd) (anchor i j Ω) (k,l) = _
  rw [onColumns_apply]
  change d k (anchor i j Ω (k,l)) = anchor i j Ω (k,l)
  by_cases h : (k,l) = (i,j)
  · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    simpa only [anchor, lp.single_apply_self] using hΩ
  · rw [show anchor i j Ω (k,l) = 0 from lp.single_apply_ne _ _ _ h, map_zero]

private theorem onRows_diagonal_anchor
    (d : J → H →L[ℂ] H) (hd : ∀ j, IsStarProjection (d j))
    (i : I) (j : J) (Ω : H) (hΩ : d j Ω = Ω) :
    onRows (I := I) (J := J) (H := H) (diagonalProjection d hd) (anchor i j Ω) = anchor i j Ω := by
  ext ⟨k,l⟩
  change onRows (I := I) (J := J) (H := H) (diagonalProjection d hd) (anchor i j Ω) (k,l) = _
  rw [onRows_apply]
  change d l (anchor i j Ω (k,l)) = anchor i j Ω (k,l)
  by_cases h : (k,l) = (i,j)
  · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    simpa only [anchor, lp.single_apply_self] using hΩ
  · rw [show anchor i j Ω (k,l) = 0 from lp.single_apply_ne _ _ _ h, map_zero]

/-- When the two units have diagonal form, the anchor fixed by both
anchor projections belongs to the actual cut Hilbert space. -/
def supportedAnchor
    (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (d : I → H →L[ℂ] H) (e : J → H →L[ℂ] H)
    (hd : ∀ i, IsStarProjection (d i)) (he : ∀ j, IsStarProjection (e j))
    (hf1 : f 1 = diagonalProjection d hd) (hg1 : g 1 = diagonalProjection e he)
    (i : I) (j : J) (Ω : H) (hi : d i Ω = Ω) (hj : e j Ω = Ω) :
    SupportSubspace (jointSupport (gridLeft (J := J) f) (gridRight (I := I) g)) := by
  refine ⟨anchor i j Ω, mem_supportSubspace.mpr ?_⟩
  change onColumns (I := I) (J := J) (H := H) (f 1) (onRows (I := I) (J := J) (H := H) (g 1) (anchor i j Ω)) = _
  rw [hf1, hg1, onRows_diagonal_anchor e he i j Ω hj, onColumns_diagonal_anchor d hd i j Ω hi]

/-- The exact Tomita-style coefficient is unchanged by passing to the
joint support Hilbert space. The anchor here is an actual vector on
the restricted space on which the two unital actions commute. -/
theorem norm_sq_joint_grid_anchor
    (f : A →⋆ₙₐ[ℂ] (Family I H →L[ℂ] Family I H))
    (g : B →⋆ₙₐ[ℂ] (Family J H →L[ℂ] Family J H))
    (hc : ∀ a b i k j l, Commute (block (f a) i k) (block (g b) j l))
    (d : I → H →L[ℂ] H) (e : J → H →L[ℂ] H)
    (hd : ∀ i, IsStarProjection (d i)) (he : ∀ j, IsStarProjection (e j))
    (hf1 : f 1 = diagonalProjection d hd) (hg1 : g 1 = diagonalProjection e he)
    (i : I) (j : J) (Ω : H) (hi : d i Ω = Ω) (hj : e j Ω = Ω)
    (a : A) (b : B) (ha : IsStarProjection a) (hb : IsStarProjection b) :
    let F := gridLeft (J := J) f
    let G := gridRight (I := I) g
    let h := commute_gridLeft_gridRight f g hc
    let ξ := supportedAnchor f g d e hd he hf1 hg1 i j Ω hi hj
    ‖jointLeft F G h a (jointRight F G h b ξ)‖ ^ 2 =
      (⟪block (f a) i i Ω,block (g b) j j Ω⟫_ℂ).re := by
  change ‖onColumns (I := I) (J := J) (H := H) (f a) (onRows (I := I) (J := J) (H := H) (g b) (anchor i j Ω))‖ ^ 2 = _
  exact norm_sq_induced_matrix_anchor (f a) (g b) (ha.map f) (hb.map g) (hc a b) i j Ω

end Grid

end Candidate2SpatialCut

#print axioms Candidate2SpatialCut.varyingDiagonal
#print axioms Candidate2SpatialCut.isStarProjection_diagonalProjection
#print axioms Candidate2SpatialCut.diagonalProjection_block
#print axioms Candidate2SpatialCut.eq_diagonalProjection_of_blocks
#print axioms Candidate2SpatialCut.restrictAction
#print axioms Candidate2SpatialCut.commute_restrictAction
#print axioms Candidate2SpatialCut.isStarProjection_jointSupport
#print axioms Candidate2SpatialCut.jointLeft
#print axioms Candidate2SpatialCut.jointRight
#print axioms Candidate2SpatialCut.commute_jointLeft_jointRight
#print axioms Candidate2SpatialCut.commute_gridLeft_gridRight
#print axioms Candidate2SpatialCut.supportedAnchor
#print axioms Candidate2SpatialCut.norm_sq_joint_grid_anchor
