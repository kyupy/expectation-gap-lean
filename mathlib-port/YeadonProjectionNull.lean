import ProjectionJoinComparison

/-! In a finite von Neumann algebra, separately re-embedding a sequence
of orthogonal initial projections preserves strong convergence to zero.
This is the geometric core of the orbit-hull construction of a trace. -/

noncomputable section
open ContinuousLinearMap Filter Set Topology
open scoped Classical InnerProductSpace
namespace ExpectationGap.YeadonProjectionNull
open FiniteIncreasingComparison ProjectionJoinComparison InfiniteProjectionCorner
open FiniteUnitaryExtension ProjectionCornerCases CentralSupport OrthogonalPartialIsometrySum
set_option maxHeartbeats 950000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem flip {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p*q=q) : q*p=q := by
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq] using congrArg star h

omit [CompleteSpace H] in
private theorem trans_fix {p q t : Op} (hpq : p*q=q) (hqt : q*t=t) : p*t=t := by
  calc
    _ = p*(q*t) := congrArg (p*·) hqt.symm
    _ = t := by rw [← mul_assoc,hpq,hqt]

private theorem fix_of_range {p q : Op} (hp : IsStarProjection p) (h : q.range ≤ p.range) :
    p*q=q := by
  ext x
  obtain ⟨y,hy⟩ := h (show q x ∈ q.range from ⟨x,rfl⟩)
  change p (q x)=q x
  rw [← hy]
  exact DFunLike.congr_fun hp.isIdempotentElem.eq y

private theorem eq_of_range {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p.range=q.range) : p=q :=
  (flip hq hp (fix_of_range hq h.le)).symm.trans (fix_of_range hp h.ge)

/-- Monotone projection convergence to the concrete closed join. -/
theorem tendsto_join {P : ℕ → Op} (hp : ∀ n, IsStarProjection (P n))
    (hmono : ∀ n m, n ≤ m → P m*P n=P n) (x : H) :
    Tendsto (fun n => P n x) atTop (𝓝 (join P x)) := by
  let K (n : ℕ) := (P n).range
  let : ∀ n : ℕ, CompleteSpace (K n) := fun n => (hp n).isIdempotentElem.isClosed_range.completeSpace_coe
  let : CompleteSpace (⨆ n, K n).topologicalClosure := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hK : Monotone K := by
    rintro n m hnm _ ⟨y,rfl⟩
    exact ⟨P n y,DFunLike.congr_fun (hmono n m hnm) y⟩
  have hspan : (⨆ n, K n).topologicalClosure=(join P).range := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_) (join_proj P).isIdempotentElem.isClosed_range
      rintro _ ⟨y,rfl⟩
      exact ⟨P n y,DFunLike.congr_fun (join_dom hp n) y⟩
    · rw [show join P = coverProjection (range P) from rfl,coverProjection_range]
      unfold spanClosure
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨n,rfl⟩,y,rfl⟩
      rw [(hp n).isSelfAdjoint.star_eq,(hp n).isIdempotentElem.eq]
      exact (Submodule.le_topologicalClosure _) ((le_iSup K n) (show P n y ∈ K n from ⟨y,rfl⟩))
  have hKn (n : ℕ) : (K n).starProjection=P n :=
    eq_of_range isStarProjection_starProjection (hp n) (Submodule.range_starProjection _)
  have hKC : (⨆ n, K n).topologicalClosure.starProjection=join P :=
    eq_of_range isStarProjection_starProjection (join_proj P) ((Submodule.range_starProjection _).trans hspan)
  simpa only [hKn,hKC] using Submodule.starProjection_tendsto_closure_iSup K hK x

/-- Reversing projections by complement reverses subequivalence in a
finite algebra, even when the target contains an unfilled part. -/
theorem compl_subequiv (M : VonNeumannAlgebra H) {p q : Op} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hf : IsFinite M 1) (h : Subequiv M p q) (hqM : q ∈ M) :
    Subequiv M (1-q) (1-p) := by
  obtain ⟨v,hvM,hi,hqv⟩ := h
  have ht := final_isProjection hp hi
  obtain ⟨U,hU,hiU,hoU,hv⟩ := exists_unitary_extension M (one_mem M) hvM (IsStarProjection.one _) hf
    hp ht hi rfl (one_mul _) (one_mul _)
  have h0 : (1-q)*(U*p)=0 := by rw [hv,sub_mul,one_mul,hqv,sub_self]
  have h1 : (p*star U)*(1-q)=0 := by
    simpa only [star_mul,star_zero,hp.isSelfAdjoint.star_eq,hq.one_sub.isSelfAdjoint.star_eq] using congrArg star h0
  refine ⟨star U*(1-q),mul_mem (star_mem hU) (sub_mem (one_mem M) hqM),?_,?_⟩
  · rw [star_mul (star U) (1-q),star_star,hq.one_sub.isSelfAdjoint.star_eq]
    calc
      _ = (1-q)*((U*star U)*(1-q)) := by simp only [mul_assoc]
      _ = _ := by rw [hoU,one_mul,hq.one_sub.isIdempotentElem.eq]
  · rw [sub_mul,one_mul,← mul_assoc p,h1,sub_zero]

def tail (P : ℕ → Op) (n : ℕ) : Op := join (fun k => P (n+k))

theorem tail_anti (P : ℕ → Op) (hp : ∀ n, IsStarProjection (P n)) (n m : ℕ) (hnm : n ≤ m) :
    tail P n*tail P m=tail P m := by
  apply join_le (fun k => hp (m+k)) (join_proj _)
  intro k
  have he : n+(m-n+k)=m+k := by omega
  simpa only [tail,he] using join_dom (p := fun j => P (n+j)) (fun j => hp (n+j)) (m-n+k)

private theorem comp_inc {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p*q=q) : (1-q)*(1-p)=1-p := by
  rw [sub_mul,one_mul,mul_sub,mul_one,flip hp hq hpq,sub_self,sub_zero]

private theorem prefix_join_one (P : ℕ → Op) (hp : ∀ n, IsStarProjection (P n))
    (ho : ∀ i j, i ≠ j → P i*P j=0) :
    join (fun n => 1-tail P n)=1 := by
  let J := join (fun n => 1-tail P n)
  have ht (n : ℕ) : IsStarProjection (tail P n) := join_proj _
  have hj (n : ℕ) : J*(1-tail P n)=1-tail P n := join_dom (fun k => (ht k).one_sub) n
  have hpj (n : ℕ) : J*P n=P n := by
    have h := annihilates_cover (range (fun k => P ((n+1)+k))) (P n) (by
      rintro _ ⟨k,rfl⟩
      rw [(hp _).isSelfAdjoint.star_eq,(hp _).isIdempotentElem.eq,ho n _ (by omega)])
    change P n*tail P (n+1)=0 at h
    have h' : tail P (n+1)*P n=0 := by
      simpa only [star_mul,(hp n).isSelfAdjoint.star_eq,(ht _).isSelfAdjoint.star_eq,star_zero] using congrArg star h
    exact trans_fix (hj (n+1)) (by rw [sub_mul,one_mul,h',sub_zero])
  have hJ0 : J*join P=join P := join_le hp (join_proj _) hpj
  have h0 : J*(1-join P)=1-join P := by simpa only [tail,Nat.zero_add] using hj 0
  rw [mul_sub,mul_one,hJ0] at h0
  exact sub_left_inj.mp h0

/-- Yeadon's projection-null lemma: the target sequence need not be
orthogonal and the finite algebra need not be a factor. -/
theorem tendsto_zero_of_orthogonal_equiv (M : VonNeumannAlgebra H) (hf : IsFinite M 1)
    (p q v : ℕ → Op) (hp : ∀ n, IsStarProjection (p n)) (hvM : ∀ n, v n ∈ M)
    (hi : ∀ n, star (v n)*v n=p n) (ho : ∀ n, v n*star (v n)=q n)
    (horth : ∀ i j, i ≠ j → p i*p j=0) (x : H) :
    Tendsto (fun n => q n x) atTop (𝓝 0) := by
  have hq (n : ℕ) : IsStarProjection (q n) := ho n ▸ final_isProjection (hp n) (hi n)
  have hpM (n : ℕ) : p n ∈ M := hi n ▸ mul_mem (star_mem (hvM n)) (hvM n)
  have hqM (n : ℕ) : q n ∈ M := ho n ▸ mul_mem (hvM n) (star_mem (hvM n))
  let A (n : ℕ) := 1-tail p n
  let B (n : ℕ) := 1-tail q n
  have hA (n : ℕ) : IsStarProjection (A n) := (join_proj _).one_sub
  have hB (n : ℕ) : IsStarProjection (B n) := (join_proj _).one_sub
  have hAM (n : ℕ) : A n ∈ M := sub_mem (one_mem M) (join_mem M (fun k => hpM (n+k)))
  have hBM (n : ℕ) : B n ∈ M := sub_mem (one_mem M) (join_mem M (fun k => hqM (n+k)))
  have hAm (i j : ℕ) (hij : i ≤ j) : A j*A i=A i :=
    comp_inc (join_proj _) (join_proj _) (tail_anti p hp i j hij)
  have hBm (i j : ℕ) (hij : i ≤ j) : B j*B i=B i :=
    comp_inc (join_proj _) (join_proj _) (tail_anti q hq i j hij)
  have hAT : join A=1 := prefix_join_one p hp horth
  have hsub (n : ℕ) : Subequiv M (A n) (B n) := by
    apply compl_subequiv M (join_proj _) (join_proj _) hf _ (join_mem M (fun k => hpM (n+k)))
    exact join_subequiv_of_initial_orthogonal M (fun k => p (n+k)) (fun k => q (n+k)) (fun k => v (n+k))
      (join_proj _) (fun k => hp (n+k)) (fun k => hvM (n+k)) (fun k => hi (n+k)) (fun k => ho (n+k))
      (fun i j hij => horth _ _ (by omega)) (fun k => join_dom (fun l => hp (n+l)) k)
  let R := join B
  have hR : IsStarProjection R := join_proj _
  have hRM : R ∈ M := join_mem M hBM
  have hRF : IsFinite M R := finite_of_subprojection M (one_mem M) hRM (IsStarProjection.one _) hR (one_mul _) hf
  have hA1 : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (A n)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (1 : Op))) := by
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro y z
    have hh := tendsto_join hA hAm y
    rw [hAT] at hh
    exact Filter.Tendsto.inner tendsto_const_nhds hh
  obtain ⟨w,hwM,hwi,hRw⟩ := subequiv_of_increasing M A hRM hAM hA (IsStarProjection.one _)
    hR hRF hAm (fun n => one_mul _) hA1 (fun n => by
      obtain ⟨w,hw,hwi,hBw⟩ := hsub n
      exact ⟨w,hw,hwi,trans_fix (join_dom hB n) hBw⟩)
  have hwo := hf w hwM hwi (one_mul _)
  have hReq : R=1 := by
    calc
      _ = R*(w*star w) := by rw [hwo,mul_one]
      _ = 1 := by rw [← mul_assoc,hRw,hwo]
  have hBx := tendsto_join hB hBm x
  change Tendsto (fun n => B n x) atTop (𝓝 (R x)) at hBx
  rw [hReq] at hBx
  have htail : Tendsto (fun n => tail q n x) atTop (𝓝 0) := by
    simpa only [B,sub_apply,one_apply_eq_self,sub_sub_cancel,sub_self,Pi.sub_apply] using
      (tendsto_const_nhds (x := x)).sub hBx
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp htail)
  intro n
  have hn : tail q n*q n=q n := by simpa only [tail,Nat.add_zero] using join_dom (fun k => hq (n+k)) 0
  have hr := DFunLike.congr_fun (flip (join_proj _) (hq n) hn) x
  change q n (tail q n x) = q n x at hr
  rw [← hr]
  exact ((q n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hq n).norm_le)

end ExpectationGap.YeadonProjectionNull
#print axioms ExpectationGap.YeadonProjectionNull.tendsto_zero_of_orthogonal_equiv
