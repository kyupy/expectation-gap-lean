import ProjectionDominatedCover
import NormalizeNormalExpectation

/-! Realize the abstract dominated-cover projection system by actual
Loewner-ordered star projections in a concrete von Neumann algebra. -/
noncomputable section
open Set
open scoped ComplexOrder

namespace ExpectationGap.ConcreteProjectionSystem
open ConcreteVectorState CentralSupport ProjectionDominatedCover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] ConcreteVectorState.cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

abbrev Proj (M : VonNeumannAlgebra H) := {p : M.toStarSubalgebra // IsStarProjection p}

instance projBot (M : VonNeumannAlgebra H) : OrderBot (Proj M) where
  bot := ⟨0, IsStarProjection.zero _⟩
  bot_le p := p.property.nonneg

instance projTop (M : VonNeumannAlgebra H) : OrderTop (Proj M) where
  top := ⟨1, IsStarProjection.one _⟩
  le_top p := show p.val ≤ (1 : M.toStarSubalgebra) from sub_nonneg.mp p.property.one_sub.nonneg

theorem left_fix_of_le {M : VonNeumannAlgebra H} {p q : Proj M} (h : q ≤ p) :
    p.val * q.val = q.val := by
  have hq : p.val * q.val * p.val = q.val :=
    p.property.conjugate_of_nonneg_of_le q.property.nonneg h
  calc
    _ = p.val * (p.val * q.val * p.val) := congrArg (p.val * ·) hq.symm
    _ = q.val := by rw [← mul_assoc p.val (p.val*q.val) p.val,
        ← mul_assoc p.val p.val q.val, p.property.isIdempotentElem.eq, hq]

theorem right_fix_of_le {M : VonNeumannAlgebra H} {p q : Proj M} (h : q ≤ p) :
    q.val * p.val = q.val := by
  simpa only [star_mul,p.property.isSelfAdjoint.star_eq,q.property.isSelfAdjoint.star_eq]
    using congrArg star (left_fix_of_le h)

theorem sub_projection_of_fix {M : VonNeumannAlgebra H} {p q : Proj M}
    (h : p.val * q.val = q.val) : IsStarProjection (p.val-q.val) := by
  have hR : q.val*p.val=q.val := by
    simpa only [star_mul,p.property.isSelfAdjoint.star_eq,q.property.isSelfAdjoint.star_eq]
      using congrArg star h
  rw [isStarProjection_iff']
  constructor
  · simp only [sub_mul,mul_sub,p.property.isIdempotentElem.eq,q.property.isIdempotentElem.eq,
      h,hR,sub_self,sub_zero]
  · simp only [star_sub,p.property.isSelfAdjoint.star_eq,q.property.isSelfAdjoint.star_eq]

theorem le_of_left_fix {M : VonNeumannAlgebra H} {p q : Proj M}
    (h : p.val * q.val = q.val) : q ≤ p :=
  show q.val ≤ p.val from sub_nonneg.mp (sub_projection_of_fix h).nonneg

def ops {M : VonNeumannAlgebra H} (S : Set (Proj M)) : Set (H →L[ℂ] H) :=
  (fun x : Proj M => x.val.val) '' S

theorem ops_subset (M : VonNeumannAlgebra H) (S : Set (Proj M)) : ops S ⊆ M := by
  rintro _ ⟨x,_,rfl⟩
  exact x.val.property

def geometricCover (M : VonNeumannAlgebra H) (S : Set (Proj M)) : Proj M :=
  ⟨⟨coverProjection (ops S), coverProjection_mem M (ops_subset M S)⟩, by
    rw [isStarProjection_iff']
    let h := coverProjection_projection (ops S)
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩⟩

def system (M : VonNeumannAlgebra H) : ProjectionSystem (P := Proj M) where
  orth p q := p.val*q.val=0
  symm := by
    intro p q h
    simpa only [star_mul,p.property.isSelfAdjoint.star_eq,q.property.isSelfAdjoint.star_eq,star_zero]
      using congrArg star h
  not_orth_self := by
    intro p h h0
    exact h (Subtype.ext (p.property.isIdempotentElem.eq.symm.trans h0))
  cover := geometricCover M
  leCover S x hx := by
    apply le_of_left_fix
    apply Subtype.ext
    have h := coverProjection_mul_initial (C := ops S) (show x.val.val ∈ ops S from ⟨x,hx,rfl⟩)
    have hx' : IsStarProjection x.val.val := x.property.map M.toStarSubalgebra.subtype
    change coverProjection (ops S) * x.val.val = x.val.val
    rw [hx'.isSelfAdjoint.star_eq,hx'.isIdempotentElem.eq] at h
    exact h
  coverLe S p hp := by
    apply le_of_left_fix
    apply Subtype.ext
    apply carrier_mul_coverProjection (p.property.map M.toStarSubalgebra.subtype)
    rintro _ ⟨x,hx,rfl⟩
    exact congrArg Subtype.val (right_fix_of_le (hp x hx))
  exists_residual q p h hp := by
    let r : Proj M := ⟨p.val-q.val,sub_projection_of_fix (left_fix_of_le h)⟩
    have hrp : r ≤ p := sub_le_self _ q.property.nonneg
    have hr0 : r ≠ ⊥ := fun hz => hp (Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hz)).symm)
    have hrq : r.val*q.val=0 := by
      change (p.val-q.val)*q.val=0
      rw [sub_mul,left_fix_of_le h,q.property.isIdempotentElem.eq,sub_self]
    refine ⟨r,hrp,hr0,fun x hx y hy => ?_⟩
    calc
      y.val*x.val = (y.val*r.val)*(q.val*x.val) := by rw [right_fix_of_le hy,left_fix_of_le hx]
      _ = y.val*(r.val*q.val)*x.val := by simp only [mul_assoc]
      _ = 0 := by rw [hrq,mul_zero,zero_mul]

end ExpectationGap.ConcreteProjectionSystem
#print axioms ExpectationGap.ConcreteProjectionSystem.system
