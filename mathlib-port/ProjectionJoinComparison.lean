import FiniteIncreasingComparison
import Mathlib.Analysis.SpecificLimits.Normed

/-! Countable join subequivalence by a geometrically weighted row.
Nothing assumes orthogonality of the final projections. -/

noncomputable section
open ContinuousLinearMap Set Filter Topology
open scoped Classical CStarAlgebra InnerProductSpace InnerProduct
namespace ExpectationGap.ProjectionJoinComparison
open CentralSupport InfiniteProjectionCorner FiniteIncreasingComparison
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Same-algebra bounded polar factor. A source support for the given
operator is retained, and the final support fixes the operator exactly. -/
theorem exists_range_partial (M : VonNeumannAlgebra H) {t r : Op} (htM : t ∈ M)
    (hr : IsStarProjection r) (htr : t*r=t) :
    ∃ v ∈ M, v*star v*v=v ∧ v*r=v ∧ (v*star v)*t=t := by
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
    ext x
    obtain ⟨a, ha⟩ := hKr (K.starProjection_apply_mem x)
    change r (K.starProjection x) = K.starProjection x
    rw [← ha]
    exact DFunLike.congr_fun hr.isIdempotentElem.eq a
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
  have ht : v*d=t := ContinuousLinearMap.ext hvd
  refine ⟨v,hvM,hv_cube,hvr,?_⟩
  calc
    _ = (v*star v)*(v*d) := congrArg ((v*star v)*·) ht.symm
    _ = t := by rw [← mul_assoc,hv_cube,ht]

/-- Countable projection join in the original algebra, regardless of overlap. -/
def join (p : ℕ → Op) : Op := coverProjection (range p)

theorem join_mem (M : VonNeumannAlgebra H) {p : ℕ → Op} (h : ∀ n, p n ∈ M) :
    join p ∈ M := coverProjection_mem M (by rintro _ ⟨n,rfl⟩; exact h n)

theorem join_proj (p : ℕ → Op) : IsStarProjection (join p) := coverProjection_projection _

theorem join_dom {p : ℕ → Op} (h : ∀ n, IsStarProjection (p n)) (n : ℕ) :
    join p*p n=p n := by
  simpa only [join, (h n).isSelfAdjoint.star_eq, (h n).isIdempotentElem.eq]
    using coverProjection_mul_initial (mem_range_self (f := p) n)

theorem join_le {p : ℕ → Op} (hp : ∀ n, IsStarProjection (p n)) {r : Op} (hr : IsStarProjection r)
    (h : ∀ n, r*p n=p n) : r*join p=join p := by
  apply carrier_mul_coverProjection hr
  rintro _ ⟨n,rfl⟩
  simpa only [star_mul, (hp n).isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] using congrArg star (h n)

/-- Orthogonal pₙ below a single s and equivalent (possibly overlapping)
qₙ yield a single embedding of the full join of the qₙ into s. -/
theorem join_subequiv_of_initial_orthogonal (M : VonNeumannAlgebra H)
    (p q v : ℕ → Op) {s : Op} (hs : IsStarProjection s)
    (hp : ∀ n, IsStarProjection (p n)) (hv : ∀ n, v n ∈ M)
    (hi : ∀ n, star (v n)*v n=p n) (ho : ∀ n, v n*star (v n)=q n)
    (horth : ∀ i j, i ≠ j → p i*p j=0) (hle : ∀ n, s*p n=p n) :
    Subequiv M (join q) s := by
  let c (n : ℕ) : ℝ := (1/2:ℝ)^n
  have hc (n : ℕ) : 0<c n := pow_pos (by norm_num) n
  have hsum : Summable (fun n => c n • v n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
    intro n
    have hh := (hp n).norm_le
    rw [← hi n,CStarRing.norm_star_mul_self] at hh
    have hn : ‖v n‖ ≤ 1 := by nlinarith [norm_nonneg (v n)]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hc n)]
    exact mul_le_of_le_one_right (hc n).le hn
  let T := ∑' n, c n • v n
  have hTm : T ∈ M := by
    rw [← M.commutant_commutant]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb => ?_
    rw [show T = ∑' n, c n • v n from rfl, ← hsum.tsum_mul_left b, ← hsum.tsum_mul_right b]
    apply tsum_congr
    intro n
    rw [mul_smul_comm,smul_mul_assoc]
    exact congrArg (c n • ·) (VonNeumannAlgebra.mem_commutant_iff.mp hb (v n) (hv n)).symm
  have hvr (n : ℕ) : v n*p n=v n := mul_initial_eq_self (hp n) (hi n)
  have hflip (n : ℕ) : p n*s=p n := by
    simpa only [star_mul,(hp n).isSelfAdjoint.star_eq,hs.isSelfAdjoint.star_eq] using congrArg star (hle n)
  have hTs : T*s=T := by
    change (∑' n, c n • v n)*s=∑' n, c n • v n
    rw [← hsum.tsum_mul_right s]
    apply tsum_congr fun n => ?_
    rw [smul_mul_assoc]
    apply congrArg (c n • ·)
    calc
      _ = (v n*p n)*s := congrArg (· *s) (hvr n).symm
      _ = _ := by rw [mul_assoc,hflip,hvr]
  have hTn (n : ℕ) : T*p n=c n • v n := by
    change (∑' i, c i • v i)*p n=c n • v n
    rw [← hsum.tsum_mul_right (p n), tsum_eq_single n, smul_mul_assoc,hvr]
    intro m hmn
    rw [smul_mul_assoc]
    have hmn' : v m*p n=0 := by
      calc
        _ = (v m*p m)*p n := congrArg (· *p n) (hvr m).symm
        _ = _ := by rw [mul_assoc,horth _ _ hmn,mul_zero]
    rw [hmn',smul_zero]
  obtain ⟨w,hwM,hw,hws,hwt⟩ := exists_range_partial M hTm hs hTs
  have hwproj : IsStarProjection (w*star w) := by
    rw [isStarProjection_iff']
    exact ⟨by rw [← mul_assoc,hw],by simp only [star_mul,star_star]⟩
  have hq (n : ℕ) := final_isProjection (hp n) (hi n)
  have hqP (n : ℕ) : IsStarProjection (q n) := ho n ▸ hq n
  have hqM (n : ℕ) : q n ∈ M := ho n ▸ mul_mem (hv n) (star_mem (hv n))
  have hwt' (n : ℕ) : (w*star w)*v n=v n := by
    have hn := congrArg (· *p n) hwt
    rw [mul_assoc (w*star w),hTn,mul_smul_comm] at hn
    exact (smul_right_injective _ (hc n).ne') hn
  have hQ (n : ℕ) : (w*star w)*q n=q n := by rw [← ho n, ← mul_assoc,hwt']
  let Q := join q
  have hJ : (w*star w)*Q=Q := join_le hqP hwproj hQ
  have hsw : s*star w=star w := by simpa only [star_mul,hs.isSelfAdjoint.star_eq] using congrArg star hws
  refine ⟨star w*Q,mul_mem (star_mem hwM) (join_mem M hqM),?_,?_⟩
  · rw [star_mul,star_star,(join_proj q).isSelfAdjoint.star_eq]
    change Q* w*(star w*Q)=Q
    calc
      _ = Q*((w*star w)*Q) := by simp only [mul_assoc]
      _ = Q := by rw [hJ,(join_proj q).isIdempotentElem.eq]
  · rw [← mul_assoc,hsw]

end ExpectationGap.ProjectionJoinComparison
#print axioms ExpectationGap.ProjectionJoinComparison.join_subequiv_of_initial_orthogonal
