import PinchRefinementContradiction

/-!
# Compressing a Hilbert correspondence to a corner

For a projection `p`, the corner Hilbert space is the closed range of
the star projection `L(p) R(p)`. A non-unital star homomorphism of the
corner algebra into the ambient algebra sending its unit to `p`
induces commuting unital left and opposite-right actions on this range.
The subtype inclusion is isometric and intertwines the diagonal action.
No assertion about the existence or absence of central vectors is used
to construct the corner actions.
-/

noncomputable section

open ContinuousLinearMap
open MulOpposite
open scoped InnerProductSpace

namespace Candidate2Corner

local notation "𝓑(" K ")" => (K →L[ℂ] K)

section ProjectionRange

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An orthogonal projection and its closed-range Hilbert space. -/
structure HilbertProjection (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] where
  op : 𝓑(K)
  projection : IsStarProjection op

def HilbertProjection.space (D : HilbertProjection K) : Submodule ℂ K :=
  D.op.range

theorem HilbertProjection.isClosed_space (D : HilbertProjection K) :
    IsClosed (D.space : Set K) :=
  D.projection.isIdempotentElem.isClosed_range

instance (D : HilbertProjection K) : CompleteSpace D.space :=
  D.isClosed_space.completeSpace_coe

/-- The isometric inclusion of the closed range. -/
def HilbertProjection.inclusion (D : HilbertProjection K) : D.space →ₗᵢ[ℂ] K :=
  D.space.subtypeₗᵢ

@[simp] theorem HilbertProjection.inclusion_apply (D : HilbertProjection K) (x : D.space) :
    D.inclusion x = (x : K) := rfl

/-- The component of an ambient vector in the closed range. -/
def HilbertProjection.vector (D : HilbertProjection K) (x : K) : D.space :=
  ⟨D.op x, x, rfl⟩

@[simp] theorem HilbertProjection.inclusion_vector (D : HilbertProjection K) (x : K) :
    D.inclusion (D.vector x) = D.op x := rfl

theorem HilbertProjection.apply_of_range (D : HilbertProjection K) (x : D.space) :
    D.op x = (x : K) := by
  obtain ⟨y, hy⟩ := x.property
  change D.op y = (x : K) at hy
  rw [← hy]
  exact congrArg (fun f : 𝓑(K) => f y) D.projection.isIdempotentElem.eq

/-- A commuting operator restricts continuously to the range. -/
def HilbertProjection.onRange (D : HilbertProjection K) (T : 𝓑(K)) (hT : Commute T D.op) :
    D.space →L[ℂ] D.space :=
  T.restrict fun v hv => by
    obtain ⟨w, hw⟩ := hv
    change D.op w = v at hw
    refine ⟨T w, ?_⟩
    change D.op (T w) = T v
    rw [← hw]
    exact congrArg (fun f : 𝓑(K) => f w) hT.eq.symm

@[simp] theorem HilbertProjection.coe_onRange (D : HilbertProjection K) (T : 𝓑(K))
    (hT : Commute T D.op) (x : D.space) : ((D.onRange T hT x : D.space) : K) = T x := rfl

theorem HilbertProjection.norm_onRange_le (D : HilbertProjection K) (T : 𝓑(K))
    (hT : Commute T D.op) : ‖D.onRange T hT‖ ≤ ‖T‖ :=
  (D.onRange T hT).opNorm_le_bound (norm_nonneg T) fun x => T.le_opNorm (x : K)

theorem HilbertProjection.apply_eq_self_of_mul_eq (D : HilbertProjection K) {T : 𝓑(K)}
    (hT : T * D.op = D.op) (x : D.space) : T x = (x : K) :=
  calc
    _ = T (D.op x) := congrArg T (D.apply_of_range x).symm
    _ = D.op x := congrArg (fun f : 𝓑(K) => f x) hT
    _ = _ := D.apply_of_range x

/-- A corner action, potentially non-unital on the ambient Hilbert space,
becomes unital when the action of its unit fixes the closed range. -/
def HilbertProjection.restrictAction {C : Type*} [CStarAlgebra C] (D : HilbertProjection K)
    (ρ : C →⋆ₙₐ[ℂ] 𝓑(K)) (h : ∀ a, Commute (ρ a) D.op) (h₁ : ρ 1 * D.op = D.op) :
    C →⋆ₐ[ℂ] 𝓑(D.space) where
  toFun a := D.onRange (ρ a) (h a)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (D.apply_eq_self_of_mul_eq h₁ x)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 0 x = 0
    rw [map_zero, zero_apply]
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (a + b) x = ρ a x + ρ b x
    rw [map_add, add_apply]
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (a * b) x = ρ a (ρ b x)
    rw [map_mul, mul_apply_eq_comp]
  commutes' t := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (algebraMap ℂ C t) x = t • (x : K)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_apply, D.apply_eq_self_of_mul_eq h₁]
  map_star' a := by
    rw [star_eq_adjoint]
    apply (eq_adjoint_iff _ _).2
    intro x y
    change ⟪ρ (star a) x, (y : K)⟫_ℂ = ⟪(x : K), ρ a y⟫_ℂ
    rw [map_star, star_eq_adjoint, adjoint_inner_left]

@[simp] theorem HilbertProjection.restrictAction_coe {C : Type*} [CStarAlgebra C]
    (D : HilbertProjection K) (ρ : C →⋆ₙₐ[ℂ] 𝓑(K))
    (h : ∀ a, Commute (ρ a) D.op) (h₁ : ρ 1 * D.op = D.op) (a : C) (x : D.space) :
    ((D.restrictAction ρ h h₁ a x : D.space) : K) = ρ a x := rfl

end ProjectionRange

section Correspondence

variable {A C K : Type*} [CStarAlgebra A] [CStarAlgebra C]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Pass a non-unital star algebra homomorphism to both opposite algebras. -/
def oppositeHom (f : C →⋆ₙₐ[ℂ] A) : Cᵐᵒᵖ →⋆ₙₐ[ℂ] Aᵐᵒᵖ where
  toFun a := op (f (unop a))
  map_zero' := by change op (f 0) = 0; rw [map_zero, op_zero]
  map_add' a b := by
    change op (f (unop a + unop b)) = op (f (unop a) + f (unop b))
    rw [map_add]
  map_mul' a b := by
    change op (f (unop b * unop a)) = op (f (unop b) * f (unop a))
    rw [map_mul]
  map_smul' t a := by
    change op (f (t • unop a)) = op (t • f (unop a))
    rw [map_smul]
  map_star' a := by
    change op (f (star (unop a))) = op (star (f (unop a)))
    rw [map_star]

private theorem commute_parent (f : C →⋆ₙₐ[ℂ] A) {p : A} (hf : f 1 = p) (a : C) :
    Commute (f a) p := by
  change f a * p = p * f a
  rw [← hf, ← map_mul, ← map_mul, mul_one, one_mul]

variable (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
  (hcomm : ∀ a b, Commute (L a) (R b))
variable {p : A} (hp : IsStarProjection p)

/-- The simultaneous left/right corner projection onto `pHp`. -/
def cornerProjection : HilbertProjection K :=
  ⟨Candidate2Refinement.block L R p,
    (hp.map L).mul ((show IsStarProjection (op p) from
      ⟨congrArg op hp.isIdempotentElem.eq, congrArg op hp.isSelfAdjoint.star_eq⟩).map R) (hcomm _ _)⟩

theorem left_parent_mul_cornerProjection :
    L p * (cornerProjection L R hcomm hp).op = (cornerProjection L R hcomm hp).op := by
  change L p * (L p * R (op p)) = L p * R (op p)
  rw [← mul_assoc, ← map_mul, hp.isIdempotentElem.eq]

theorem right_parent_mul_cornerProjection :
    R (op p) * (cornerProjection L R hcomm hp).op = (cornerProjection L R hcomm hp).op := by
  change R (op p) * (L p * R (op p)) = L p * R (op p)
  rw [← mul_assoc, ← (hcomm p (op p)).eq, mul_assoc,
    ← map_mul, ← op_mul, hp.isIdempotentElem.eq]

/-- The closed range really is the subspace fixed by left and right
multiplication by the corner unit. -/
theorem mem_corner_space_iff (x : K) :
    x ∈ (cornerProjection L R hcomm hp).space ↔ L p x = x ∧ R (op p) x = x := by
  let D := cornerProjection L R hcomm hp
  constructor
  · intro hx
    let y : D.space := ⟨x, hx⟩
    exact ⟨D.apply_eq_self_of_mul_eq (left_parent_mul_cornerProjection L R hcomm hp) y,
      D.apply_eq_self_of_mul_eq (right_parent_mul_cornerProjection L R hcomm hp) y⟩
  · rintro ⟨hx, hy⟩
    refine ⟨x, ?_⟩
    change L p (R (op p) x) = x
    rw [hy, hx]

/-- The left corner action on the range of the simultaneous projection. -/
def leftCorner (f : C →⋆ₙₐ[ℂ] A) (hf : f 1 = p) :
    C →⋆ₐ[ℂ] 𝓑((cornerProjection L R hcomm hp).space) :=
  (cornerProjection L R hcomm hp).restrictAction (L.toNonUnitalStarAlgHom.comp f)
    (fun a => ((commute_parent f hf a).map L).mul_right (hcomm _ _)) (by
      change L (f 1) * (cornerProjection L R hcomm hp).op = (cornerProjection L R hcomm hp).op
      rw [hf]
      exact left_parent_mul_cornerProjection L R hcomm hp)

/-- The opposite-right corner action on the same closed range. -/
def rightCorner (f : C →⋆ₙₐ[ℂ] A) (hf : f 1 = p) :
    Cᵐᵒᵖ →⋆ₐ[ℂ] 𝓑((cornerProjection L R hcomm hp).space) :=
  (cornerProjection L R hcomm hp).restrictAction
    (R.toNonUnitalStarAlgHom.comp (oppositeHom f)) (fun a => by
      have h : Commute (op (f (unop a))) (op p) := by
        change op (p * f (unop a)) = op (f (unop a) * p)
        exact congrArg op (commute_parent f hf (unop a)).eq.symm
      exact (hcomm p _).symm.mul_right (h.map R)) (by
        change R (op (f 1)) * (cornerProjection L R hcomm hp).op = (cornerProjection L R hcomm hp).op
        rw [hf]
        exact right_parent_mul_cornerProjection L R hcomm hp)

theorem leftCorner_intertwines (f : C →⋆ₙₐ[ℂ] A) (hf : f 1 = p) (a : C)
    (z : (cornerProjection L R hcomm hp).space) :
    L (f a) ((cornerProjection L R hcomm hp).inclusion z) =
      (cornerProjection L R hcomm hp).inclusion (leftCorner L R hcomm hp f hf a z) :=
  rfl

theorem rightCorner_intertwines (f : C →⋆ₙₐ[ℂ] A) (hf : f 1 = p) (b : Cᵐᵒᵖ)
    (z : (cornerProjection L R hcomm hp).space) :
    R (op (f (unop b))) ((cornerProjection L R hcomm hp).inclusion z) =
      (cornerProjection L R hcomm hp).inclusion (rightCorner L R hcomm hp f hf b z) :=
  rfl

theorem corner_actions_commute (f : C →⋆ₙₐ[ℂ] A) (hf : f 1 = p) (a : C) (b : Cᵐᵒᵖ) :
    Commute (leftCorner L R hcomm hp f hf a) (rightCorner L R hcomm hp f hf b) := by
  change _ * _ = _ * _
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  change (L (f a) * R (op (f (unop b)))) (z : K) = (R (op (f (unop b))) * L (f a)) (z : K)
  exact congrArg (fun T : 𝓑(K) => T (z : K)) (hcomm _ _).eq

theorem corner_block_intertwines (f : C →⋆ₙₐ[ℂ] A) (hf : f 1 = p) (a : C)
    (z : (cornerProjection L R hcomm hp).space) :
    Candidate2Refinement.block L R (f a) ((cornerProjection L R hcomm hp).inclusion z) =
      (cornerProjection L R hcomm hp).inclusion
        (Candidate2Refinement.block (leftCorner L R hcomm hp f hf) (rightCorner L R hcomm hp f hf) a z) :=
  rfl

end Correspondence

section PinchAdapter

attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

variable {A K H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The created range model supplies all transport data for local
pinching. The no-nonzero-fixed-vector condition is a separate premise. -/
theorem local_contraction_of_corner (L : A →⋆ₐ[ℂ] 𝓑(K)) (R : Aᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
    (hcomm : ∀ a b, Commute (L a) (R b)) {p : A} (hp : IsStarProjection p)
    (S : VonNeumannAlgebra H) (f : S.toStarSubalgebra →⋆ₙₐ[ℂ] A) (hf : f 1 = p)
    (hfixed : ∀ z : (cornerProjection L R hcomm hp).space,
      (∀ u : unitary S.toStarSubalgebra,
        leftCorner L R hcomm hp f hf u z = rightCorner L R hcomm hp f hf
          (op (u : S.toStarSubalgebra)) z) → z = 0) (x : K) :
    ∃ Q : Candidate2Refinement.Cut A p,
      Q.energy L R (Candidate2Refinement.block L R p x) ≤
        (15 / 16 : ℝ) * ‖Candidate2Refinement.block L R p x‖ ^ 2 :=
  Candidate2Refinement.concrete_corner_contracts L R hp S f hf
    (leftCorner L R hcomm hp f hf) (rightCorner L R hcomm hp f hf)
    (corner_actions_commute L R hcomm hp f hf) hfixed
    (cornerProjection L R hcomm hp).inclusion (corner_block_intertwines L R hcomm hp f hf)
    x ((cornerProjection L R hcomm hp).vector x) rfl

end PinchAdapter

end Candidate2Corner
