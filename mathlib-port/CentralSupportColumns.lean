import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Central-carrier and maximal orthogonal-family facts for the finite-column
localization. The corner witness interface is isolated from the choice and
closed-span arguments. -/

open Set ContinuousLinearMap
open scoped InnerProduct InnerProductSpace CStarAlgebra

namespace ExpectationGap.CentralSupport

/-- A maximal pairwise compatible subset of an arbitrary allowed set.
Neither symmetry nor reflexivity of the compatibility relation is needed. -/
theorem exists_maximal_pairwise {α : Type*} (allowed : Set α) (R : α → α → Prop) :
    ∃ s : Set α, s ⊆ allowed ∧ s.Pairwise R ∧
      ∀ x ∈ allowed, (∀ y ∈ s, x ≠ y → R x y ∧ R y x) → x ∈ s := by
  let F : Set (Set α) := {s | s ⊆ allowed ∧ s.Pairwise R}
  have hbound : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ u ∈ F, ∀ a ∈ c, a ⊆ u := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ ha => Set.subset_sUnion_of_mem ha⟩
    · intro x hx
      obtain ⟨a, ha, hx⟩ := Set.mem_sUnion.mp hx
      exact (hc ha).1 hx
    · intro x hx y hy hxy
      obtain ⟨a, ha, hx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨b, hb, hy⟩ := Set.mem_sUnion.mp hy
      obtain hab | hba := hchain.total ha hb
      · exact (hc hb).2 (hab hx) hy hxy
      · exact (hc ha).2 hx (hba hy) hxy
  obtain ⟨s, hs⟩ := zorn_subset F hbound
  refine ⟨s, hs.prop.1, hs.prop.2, ?_⟩
  intro x hx h
  have hxs : insert x s ∈ F := by
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with (he | hy)
      · rw [he]
        exact hx
      · exact hs.prop.1 hy
    · intro v hv w hw hvw
      rcases Set.mem_insert_iff.mp hv with (ev | hv)
      · rcases Set.mem_insert_iff.mp hw with (ew | hw)
        · exact (hvw (ev.trans ew.symm)).elim
        · rw [ev]
          exact (h w hw (fun e => hvw (ev.trans e))).1
      · rcases Set.mem_insert_iff.mp hw with (ew | hw)
        · rw [ew]
          exact (h v hv (fun e => hvw (e.symm.trans ew.symm))).2
        · exact hs.prop.2 hv hw hvw
  rw [← hs.eq_of_superset hxs (Set.subset_insert x s)]
  exact Set.mem_insert x s

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm-closed linear span of a set of generators. -/
def spanClosure (G : Set H) : Submodule ℂ H :=
  (Submodule.span ℂ G).topologicalClosure

private theorem spanClosure_closed (G : Set H) : IsClosed (spanClosure G : Set H) :=
  Submodule.isClosed_topologicalClosure _

private theorem subset_spanClosure (G : Set H) : G ⊆ spanClosure G :=
  (Submodule.subset_span.trans (Submodule.le_topologicalClosure _))

private theorem spanClosure_le {G : Set H} {K : Submodule ℂ H}
    (h : G ⊆ K) (hK : IsClosed (K : Set H)) : spanClosure G ≤ K :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h) hK

private theorem maps_spanClosure_of_generator (G : Set H) (a : H →L[ℂ] H)
    (ha : ∀ x ∈ G, a x ∈ spanClosure G) :
    ∀ x ∈ spanClosure G, a x ∈ spanClosure G := by
  let U : Submodule ℂ H := (spanClosure G).comap a.toLinearMap
  have hU : IsClosed (U : Set H) := (spanClosure_closed G).preimage a.continuous
  have hh : spanClosure G ≤ U := spanClosure_le ha hU
  exact fun x hx => hh hx

variable [CompleteSpace H]

/-- The generators for the central carrier are the vectors a f ξ, a∈M. -/
def carrierGenerators (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) : Set H :=
  {x | ∃ a ∈ M, ∃ y, a (f y) = x}

/-- The projection onto the closed span of M f H. -/
noncomputable def carrier (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) : H →L[ℂ] H :=
  letI : CompleteSpace (spanClosure (carrierGenerators M f)) :=
    (spanClosure_closed _).completeSpace_coe
  (spanClosure (carrierGenerators M f)).starProjection

theorem carrier_projection (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) :
    IsStarProjection (carrier M f) := by
  let : CompleteSpace (spanClosure (carrierGenerators M f)) :=
    (spanClosure_closed _).completeSpace_coe
  change IsStarProjection (spanClosure (carrierGenerators M f)).starProjection
  exact isStarProjection_starProjection

theorem carrier_range (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) :
    (carrier M f).range = spanClosure (carrierGenerators M f) := by
  let : CompleteSpace (spanClosure (carrierGenerators M f)) :=
    (spanClosure_closed _).completeSpace_coe
  change (spanClosure (carrierGenerators M f)).starProjection.range = _
  exact Submodule.range_starProjection _

/-- The closed carrier subspace is invariant under the algebra. -/
theorem carrierSpace_invariant_algebra (M : VonNeumannAlgebra H) (f : H →L[ℂ] H)
    {b : H →L[ℂ] H} (hb : b ∈ M) :
    ∀ x ∈ spanClosure (carrierGenerators M f), b x ∈ spanClosure (carrierGenerators M f) := by
  refine maps_spanClosure_of_generator _ b ?_
  rintro x ⟨a, ha, y, rfl⟩
  exact subset_spanClosure _ ⟨b * a, mul_mem hb ha, y, rfl⟩

/-- The same closed carrier subspace is invariant under the commutant
when the generating projection belongs to the algebra. -/
theorem carrierSpace_invariant_commutant (M : VonNeumannAlgebra H) {f : H →L[ℂ] H}
    (hf : f ∈ M) {b : H →L[ℂ] H} (hb : b ∈ M.commutant) :
    ∀ x ∈ spanClosure (carrierGenerators M f), b x ∈ spanClosure (carrierGenerators M f) := by
  refine maps_spanClosure_of_generator _ b ?_
  rintro x ⟨a, ha, y, rfl⟩
  apply subset_spanClosure _
  refine ⟨a, ha, b y, ?_⟩
  have hab := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb a ha) (f y)
  have hfb := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb f hf) y
  change a (b (f y)) = b (a (f y)) at hab
  change f (b y) = b (f y) at hfb
  rw [hfb, hab]

/-- The carrier lies in both M and its commutant, by the double commutant property. -/
theorem carrier_mem_central (M : VonNeumannAlgebra H) {f : H →L[ℂ] H} (hf : f ∈ M) :
    carrier M f ∈ M ∧ carrier M f ∈ M.commutant := by
  constructor
  · apply (VonNeumannAlgebra.IsStarProjection.mem_iff (carrier_projection M f) M).2
    intro a ha
    rw [carrier_range]
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2
      (carrierSpace_invariant_commutant M hf ha)
  · apply (VonNeumannAlgebra.IsStarProjection.mem_iff (carrier_projection M f) M.commutant).2
    intro a ha
    rw [M.commutant_commutant] at ha
    rw [carrier_range]
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2
      (carrierSpace_invariant_algebra M f ha)

private theorem projection_fixes_of_range {p a : H →L[ℂ] H} (hp : IsStarProjection p)
    (ha : a.range ≤ p.range) : p * a = a := by
  ext x
  obtain ⟨y, hy⟩ := ha (show a x ∈ a.range from ⟨x, rfl⟩)
  change p (a x) = a x
  change p y = a x at hy
  rw [← hy]
  exact DFunLike.congr_fun hp.isIdempotentElem.eq y

/-- The carrier dominates f as a projection: z f = f. -/
theorem carrier_mul_self (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) :
    carrier M f * f = f := by
  apply projection_fixes_of_range (carrier_projection M f)
  rw [carrier_range]
  rintro x ⟨y, rfl⟩
  exact subset_spanClosure _ ⟨1, one_mem M, y, by simp⟩

/-- The original range is contained in its carrier. -/
theorem carrier_mul_original (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) :
    carrier M f * f = f := by
  apply projection_fixes_of_range (carrier_projection M f)
  rw [carrier_range]
  rintro x ⟨y, rfl⟩
  exact subset_spanClosure _ ⟨1, one_mem _, y, by simp⟩

/-- The carrier is the least central projection dominating f, expressed
by the equivalent exact product identity between projection pairs. -/
theorem carrier_le_central_projection (M : VonNeumannAlgebra H) {f z : H →L[ℂ] H}
    (hz : IsStarProjection z) (hzc : z ∈ M.commutant) (hzf : z * f = f) :
    z * carrier M f = carrier M f := by
  apply projection_fixes_of_range hz
  rw [carrier_range]
  refine spanClosure_le ?_ hz.isIdempotentElem.isClosed_range
  rintro x ⟨a, ha, y, rfl⟩
  refine ⟨a (f y), ?_⟩
  change z (a (f y)) = a (f y)
  have hza := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hzc a ha) (f y)
  have hzf' := DFunLike.congr_fun hzf y
  change a (z (f y)) = z (a (f y)) at hza
  change z (f y) = f y at hzf'
  rw [← hza, hzf']

/-- Every nonzero self-adjoint part of a carrier sees a nonzero f–r corner.
The hypothesis r z ≠ 0 avoids requiring r ≤ z for this step. -/
theorem exists_nonzero_corner (M : VonNeumannAlgebra H) {f r : H →L[ℂ] H}
    (hf : IsSelfAdjoint f) (hr : IsSelfAdjoint r) (hne : r * carrier M f ≠ 0) :
    ∃ a ∈ M, f * a * r ≠ 0 := by
  by_contra! h
  apply hne
  have hk : spanClosure (carrierGenerators M f) ≤ r.ker := by
    refine spanClosure_le ?_ r.isClosed_ker
    rintro x ⟨a, ha, y, rfl⟩
    have hab : r * (a * f) = 0 := by
      simpa only [star_mul, star_star, hf.star_eq, hr.star_eq, star_zero]
        using congrArg star (h (star a) (star_mem ha))
    exact DFunLike.congr_fun hab y
  ext x
  change r (carrier M f x) = 0
  have hx : carrier M f x ∈ (carrier M f).range := ⟨x, rfl⟩
  rw [carrier_range] at hx
  exact hk hx

/-- Vectors from the initial supports of the candidate partial isometries. -/
def coverGenerators (C : Set (H →L[ℂ] H)) : Set H :=
  {x | ∃ v ∈ C, ∃ y, (star v * v) y = x}

/-- Projection onto the closed sum of the initial-support spaces. -/
noncomputable def coverProjection (C : Set (H →L[ℂ] H)) : H →L[ℂ] H :=
  letI : CompleteSpace (spanClosure (coverGenerators C)) :=
    (spanClosure_closed _).completeSpace_coe
  (spanClosure (coverGenerators C)).starProjection

theorem coverProjection_projection (C : Set (H →L[ℂ] H)) :
    IsStarProjection (coverProjection C) := by
  let : CompleteSpace (spanClosure (coverGenerators C)) :=
    (spanClosure_closed _).completeSpace_coe
  change IsStarProjection (spanClosure (coverGenerators C)).starProjection
  exact isStarProjection_starProjection

theorem coverProjection_range (C : Set (H →L[ℂ] H)) :
    (coverProjection C).range = spanClosure (coverGenerators C) := by
  let : CompleteSpace (spanClosure (coverGenerators C)) :=
    (spanClosure_closed _).completeSpace_coe
  change (spanClosure (coverGenerators C)).starProjection.range = _
  exact Submodule.range_starProjection _

theorem coverProjection_mem (M : VonNeumannAlgebra H) {C : Set (H →L[ℂ] H)}
    (hC : C ⊆ M) : coverProjection C ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (coverProjection_projection C) M).2
  intro b hb
  rw [coverProjection_range]
  apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2
  refine maps_spanClosure_of_generator _ b ?_
  rintro x ⟨v, hv, y, rfl⟩
  apply subset_spanClosure _
  refine ⟨v, hv, b y, ?_⟩
  have h := VonNeumannAlgebra.mem_commutant_iff.mp hb (star v * v)
    (mul_mem (star_mem (hC hv)) (hC hv))
  exact DFunLike.congr_fun h y

/-- Each initial support lies under the closed-sum projection. -/
theorem coverProjection_mul_initial {C : Set (H →L[ℂ] H)} {v : H →L[ℂ] H}
    (hv : v ∈ C) : coverProjection C * (star v * v) = star v * v := by
  apply projection_fixes_of_range (coverProjection_projection C)
  rw [coverProjection_range]
  rintro x ⟨y, rfl⟩
  exact subset_spanClosure _ ⟨v, hv, y, rfl⟩

theorem carrier_mul_coverProjection {C : Set (H →L[ℂ] H)} {z : H →L[ℂ] H}
    (hz : IsStarProjection z) (hC : ∀ v ∈ C, v * z = v) :
    z * coverProjection C = coverProjection C := by
  apply projection_fixes_of_range hz
  rw [coverProjection_range]
  refine spanClosure_le ?_ hz.isIdempotentElem.isClosed_range
  rintro x ⟨v, hv, y, rfl⟩
  have h₁ : (star v * v) * z = star v * v := by rw [mul_assoc, hC v hv]
  have h₂ : z * (star v * v) = star v * v := by
    simpa only [star_mul, star_star, hz.isSelfAdjoint.star_eq, mul_assoc]
      using congrArg star h₁
  exact ⟨(star v * v) y, DFunLike.congr_fun h₂ y⟩

/-- A concrete corner-polar interface. Its instance can be obtained by taking the
polar factor of the nonzero corner t=f*a*r in the same von Neumann algebra.
Only this interface is assumed by the verified covering step below. -/
def CornerWitness (M : VonNeumannAlgebra H) (f : H →L[ℂ] H) : Prop :=
  ∀ r ∈ M, IsStarProjection r → (∃ a ∈ M, f * a * r ≠ 0) →
    ∃ v ∈ M, v ≠ 0 ∧ v * star v * v = v ∧ f * v = v ∧ v * r = v

/-- Every maximal set of admissible partial isometries has full carrier once
the same-algebra corner-polar interface is supplied. The closed span of the
initial ranges is exactly the range of the central carrier; this statement
does not assume a countable family. -/
theorem exists_cover_of_cornerWitness (M : VonNeumannAlgebra H) {f : H →L[ℂ] H}
    (hfM : f ∈ M) (hf : IsStarProjection f) (hc : CornerWitness M f) :
    ∃ C : Set (H →L[ℂ] H),
      (∀ v ∈ C, v ∈ M ∧ v ≠ 0 ∧ v * star v * v = v ∧ f * v = v ∧ v * carrier M f = v) ∧
      C.Pairwise (fun v w => (star v * v) * (star w * w) = 0) ∧
      coverProjection C = carrier M f := by
  let z := carrier M f
  have hz : IsStarProjection z := carrier_projection M f
  let allowed : Set (H →L[ℂ] H) :=
    {v | v ∈ M ∧ v ≠ 0 ∧ v * star v * v = v ∧ f * v = v ∧ v * z = v}
  obtain ⟨C, hC, horth, hmax⟩ := exists_maximal_pairwise allowed
    (fun v w => (star v * v) * (star w * w) = 0)
  refine ⟨C, fun v hv => hC hv, horth, ?_⟩
  change coverProjection C = z
  by_contra hn
  let s := coverProjection C
  have hs : IsStarProjection s := coverProjection_projection C
  have hzs : z * s = s := carrier_mul_coverProjection hz (fun v hv => (hC hv).2.2.2.2)
  have hsz : s * z = s := by
    simpa only [star_mul, hz.isSelfAdjoint.star_eq, hs.isSelfAdjoint.star_eq]
      using congrArg star hzs
  let r := z - s
  have hr : IsStarProjection r := hs.sub_of_mul_eq_left hz hsz
  have hrM : r ∈ M := sub_mem (carrier_mem_central M hfM).1
    (coverProjection_mem M (fun v hv => (hC hv).1))
  have hrz : r * z = r := by dsimp [r]; rw [sub_mul, hz.isIdempotentElem.eq, hsz]
  have hrs : r * s = 0 := by dsimp [r]; rw [sub_mul, hzs, hs.isIdempotentElem.eq, sub_self]
  have hr0 : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hnonzero : r * carrier M f ≠ 0 := by change r * z ≠ 0; rwa [hrz]
  obtain ⟨v, hvM, hv0, hvp, hvf, hvr⟩ :=
    hc r hrM hr (exists_nonzero_corner M hf.isSelfAdjoint hr.isSelfAdjoint hnonzero)
  have hvz : v * z = v := by
    calc
      v * z = (v * r) * z := congrArg (· * z) hvr.symm
      _ = v := by rw [mul_assoc, hrz, hvr]
  have hvw0 (w : H →L[ℂ] H) (hw : w ∈ C) : v * (star w * w) = 0 := by
    have hsfix : s * (star w * w) = star w * w := coverProjection_mul_initial hw
    have hrf : r * (star w * w) = 0 := by
      calc
        r * (star w * w) = r * (s * (star w * w)) := congrArg (r * ·) hsfix.symm
        _ = 0 := by rw [← mul_assoc, hrs, zero_mul]
    calc
      v * (star w * w) = (v * r) * (star w * w) := congrArg (· * (star w * w)) hvr.symm
      _ = 0 := by rw [mul_assoc, hrf, mul_zero]
  have hvC : v ∈ C := by
    apply hmax v ⟨hvM, hv0, hvp, hvf, hvz⟩
    intro w hw _
    have he : (star v * v) * (star w * w) = 0 := by rw [mul_assoc, hvw0 w hw, mul_zero]
    exact ⟨he, by simpa only [star_mul, star_star, star_zero] using congrArg star he⟩
  have he : v * (star v * v) = v := (mul_assoc _ _ _).symm.trans hvp
  exact hv0 (he.symm.trans (hvw0 v hvC))

/-- Construct a nonzero partial isometry of a nonzero corner without a
pre-existing polar-decomposition theorem. Extend dξ↦tξ isometrically
on the closed range of d=√(t*t), then precompose with its projection. -/
theorem witness_of_nonzero_corner (M : VonNeumannAlgebra H)
    {f r a : H →L[ℂ] H} (hfM : f ∈ M) (hrM : r ∈ M) (haM : a ∈ M)
    (hf : IsStarProjection f) (hr : IsStarProjection r) (ha : f * a * r ≠ 0) :
    ∃ v ∈ M, v ≠ 0 ∧ v * star v * v = v ∧ f * v = v ∧ v * r = v := by
  let t := f * a * r
  have htM : t ∈ M := mul_mem (mul_mem hfM haM) hrM
  have hft : f * t = t := by dsimp [t]; rw [← mul_assoc, ← mul_assoc, hf.isIdempotentElem.eq]
  have htr : t * r = t := by dsimp [t]; rw [mul_assoc, hr.isIdempotentElem.eq]
  let d := CFC.sqrt (star t * t)
  have hds : IsSelfAdjoint d := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hd2 : d * d = star t * t := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)
  have hdt (x : H) : ‖t x‖ = ‖d x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [t.apply_norm_sq_eq_inner_adjoint_right, d.apply_norm_sq_eq_inner_adjoint_right,
      ← mul_def, ← mul_def, ← star_eq_adjoint, ← star_eq_adjoint, hds.star_eq, hd2]
  have hdc {b : H →L[ℂ] H} (hb : b ∈ M.commutant) : Commute d b := by
    have htb : Commute t b := VonNeumannAlgebra.mem_commutant_iff.mp hb t htM
    have hstb : Commute (star t) b := VonNeumannAlgebra.mem_commutant_iff.mp hb _ (star_mem htM)
    exact (hstb.mul_left htb).cfcₙ_nnreal NNReal.sqrt
  let K := d.range.topologicalClosure
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : H →ₗ[ℂ] K := d.toLinearMap.codRestrict K fun x =>
    d.range.le_topologicalClosure ⟨x, rfl⟩
  have hE : DenseRange e := by
    intro y
    rw [closure_subtype]
    have he : Subtype.val '' Set.range e = Set.range d := by
      ext x
      constructor
      · rintro ⟨y', ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨e u, ⟨u, rfl⟩, rfl⟩
    rw [he]
    exact y.property
  let u : K →ₗᵢ[ℂ] H := t.toLinearMap.extendOfIsometry hE hdt
  let v : H →L[ℂ] H := u.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hu (x : H) : u (e x) = t x := LinearMap.extendOfIsometry_eq _ hE hdt x
  have hvd (x : H) : v (d x) = t x := by
    change u (K.orthogonalProjectionOnto (d x)) = t x
    have hp : K.orthogonalProjectionOnto (d x) = e x :=
      Subtype.ext (K.starProjection_eq_self_iff.mpr (e x).property)
    rw [hp, hu]
  have hv0 : v ≠ 0 := by
    intro hv
    apply ha
    ext x
    change t x = 0
    rw [← hvd, hv, zero_apply]
  have hproj_v (x : H) : v (K.starProjection x) = v x := by
    change u (K.orthogonalProjectionOnto (K.starProjection x)) = u (K.orthogonalProjectionOnto x)
    congr 1
    apply Subtype.ext
    exact DFunLike.congr_fun K.isIdempotentElem_starProjection.eq x
  have hvv : star v * v = K.starProjection := by
    change (u.toContinuousLinearMap.comp K.orthogonalProjectionOnto)† ∘L
      (u.toContinuousLinearMap.comp K.orthogonalProjectionOnto) = _
    rw [adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
      comp_assoc, ← comp_assoc u.toContinuousLinearMap.adjoint, u.adjoint_comp_self, one_def,
      id_comp]
    rfl
  have hv_cube : v * star v * v = v := by
    rw [mul_assoc, hvv]
    exact ContinuousLinearMap.ext hproj_v
  have hf_u : ∀ y : K, f (u y) = u y := by
    refine hE.induction ?_ (isClosed_eq (f.continuous.comp u.continuous) u.continuous)
    rintro _ ⟨x, rfl⟩
    rw [hu]
    exact DFunLike.congr_fun hft x
  have hf_v : f * v = v := ContinuousLinearMap.ext fun x => hf_u (K.orthogonalProjectionOnto x)
  have hdr : d * r = d := by
    ext x
    change d (r x) = d x
    have ht0 : t (r x - x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun htr x)
    have hd0 : d (r x - x) = 0 := by
      apply norm_eq_zero.mp
      rw [← hdt, ht0, norm_zero]
    rw [map_sub] at hd0
    exact sub_eq_zero.mp hd0
  have hrd : r * d = d := by
    simpa only [hds.star_eq, hr.isSelfAdjoint.star_eq, star_mul] using congrArg star hdr
  have hKr : K ≤ r.range := by
    refine Submodule.topologicalClosure_minimal _ ?_ hr.isIdempotentElem.isClosed_range
    rintro _ ⟨x, rfl⟩
    exact ⟨d x, DFunLike.congr_fun hrd x⟩
  have hrproj : r * K.starProjection = K.starProjection := by
    apply projection_fixes_of_range hr
    simpa only [Submodule.range_starProjection] using hKr
  have hprojr : K.starProjection * r = K.starProjection := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq, (isStarProjection_starProjection
      (U := K)).isSelfAdjoint.star_eq] using congrArg star hrproj
  have hvr : v * r = v := by
    ext x
    change u (K.orthogonalProjectionOnto (r x)) = u (K.orthogonalProjectionOnto x)
    congr 1
    exact Subtype.ext (DFunLike.congr_fun hprojr x)
  have hprojM : K.starProjection ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).2
    intro b hb
    rw [Submodule.range_starProjection]
    apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2
    let U := K.comap b.toLinearMap
    have hUc : IsClosed (U : Set H) := (Submodule.isClosed_topologicalClosure _).preimage b.continuous
    apply Submodule.topologicalClosure_minimal _ _ hUc
    rintro _ ⟨x, rfl⟩
    exact d.range.le_topologicalClosure ⟨b x, DFunLike.congr_fun (hdc hb).eq x⟩
  have hvM : v ∈ M := by
    rw [← M.commutant_commutant]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb => ?_
    have hvcomm : ∀ y : K, v (b (y : H)) = b (v (y : H)) := by
      refine hE.induction ?_ (isClosed_eq
        (v.continuous.comp (b.continuous.comp continuous_subtype_val))
        (b.continuous.comp (v.continuous.comp continuous_subtype_val)))
      rintro _ ⟨x, rfl⟩
      change v (b (d x)) = b (v (d x))
      have hdbx : d (b x) = b (d x) := DFunLike.congr_fun (hdc hb).eq x
      rw [← hdbx, hvd, hvd]
      exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb t htM) x
    ext x
    change b (v x) = v (b x)
    have hpbx : K.starProjection (b x) = b (K.starProjection x) :=
      DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb _ hprojM) x
    calc
      b (v x) = b (v (K.starProjection x)) := congrArg b (hproj_v x).symm
      _ = v (b (K.starProjection x)) := (hvcomm ⟨_, K.starProjection_apply_mem x⟩).symm
      _ = v (K.starProjection (b x)) := congrArg v hpbx.symm
      _ = v (b x) := hproj_v _
  exact ⟨v, hvM, hv0, hv_cube, hf_v, hvr⟩

/-- The concrete corner witness, with the polar factor constructed above. -/
theorem cornerWitness (M : VonNeumannAlgebra H) {f : H →L[ℂ] H}
    (hfM : f ∈ M) (hf : IsStarProjection f) : CornerWitness M f := by
  rintro r hrM hr ⟨a, haM, ha⟩
  exact witness_of_nonzero_corner M hfM hrM haM hf hr ha

/-- Concrete central-carrier cover by nonzero partial isometries with
pairwise orthogonal initial supports and final supports under f. -/
theorem exists_cover (M : VonNeumannAlgebra H) {f : H →L[ℂ] H}
    (hfM : f ∈ M) (hf : IsStarProjection f) :
    ∃ C : Set (H →L[ℂ] H),
      (∀ v ∈ C, v ∈ M ∧ v ≠ 0 ∧ v * star v * v = v ∧ f * v = v ∧ v * carrier M f = v) ∧
      C.Pairwise (fun v w => (star v * v) * (star w * w) = 0) ∧
      coverProjection C = carrier M f :=
  exists_cover_of_cornerWitness M hfM hf (cornerWitness M hfM hf)

end ExpectationGap.CentralSupport
