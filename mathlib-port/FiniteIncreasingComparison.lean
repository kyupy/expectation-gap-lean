import FiniteUnitaryExtension

/-! Countable continuity of subequivalence into a finite projection:
an increasing sequence of matchable projections has a matchable limit.
The implementing partial isometries are chosen coherently, so only
separately WOT-continuous products are taken at the limit. -/

noncomputable section
open ContinuousLinearMap Set Filter Topology
open scoped Classical
namespace ExpectationGap.FiniteIncreasingComparison
open InfiniteProjectionCorner FiniteUnitaryExtension
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "WOp" => H →WOT[ℂ] H

def Subequiv (M : VonNeumannAlgebra H) (p f : Op) : Prop :=
  ∃ a ∈ M, star a*a=p ∧ f*a=a

private theorem star_on_left {a f : Op} (hf : IsStarProjection f) (h : f*a=a) :
    star a*f=star a := by simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star h

private theorem final_fix {v p : Op} (hp : IsStarProjection p) (h : star v*v=p) :
    (v*star v)*v=v := by rw [mul_assoc,h,mul_initial_eq_self hp h]

/-- Extend a specified embedding of p along p ≤ q while retaining its
entire value, if q also embeds into the same finite target f. -/
theorem extend_step (M : VonNeumannAlgebra H) {p q f a : Op} (hfM : f ∈ M) (hpM : p ∈ M)
    (hp : IsStarProjection p) (hf : IsStarProjection f)
    (hfin : IsFinite M f) (hqp : q*p=p) (haM : a ∈ M) (ha : star a*a=p)
    (hfa : f*a=a) (hb : Subequiv M q f) :
    ∃ w ∈ M, star w*w=q ∧ f*w=w ∧ w*p=a := by
  obtain ⟨b,hbM,hbi,hfb⟩ := hb
  let c := b*p
  have hcM : c ∈ M := mul_mem hbM hpM
  have hci : star c*c=p := by
    change star (b*p)*(b*p)=p
    rw [star_mul,hp.isSelfAdjoint.star_eq]
    calc
      _ = p*((star b*b)*p) := by simp only [mul_assoc]
      _ = _ := by rw [hbi,hqp,hp.isIdempotentElem.eq]
  have hfc : f*c=c := by change f*(b*p)=b*p; rw [← mul_assoc,hfb]
  have hc := mul_initial_eq_self hp hci
  have haa := mul_initial_eq_self hp ha
  have h1 : star (a*star c)*(a*star c)=c*star c := by
    rw [star_mul, star_star]
    calc
      _ = (c*(star a*a))*star c := by simp only [mul_assoc]
      _ = _ := by rw [ha,hc]
  have h2 : (a*star c)*star (a*star c)=a*star a := by
    rw [star_mul a (star c),star_star]
    calc
      _ = (a*(star c*c))*star a := by simp only [mul_assoc]
      _ = _ := by rw [hci,haa]
  obtain ⟨U,hUM,hUi,hUo,hUc⟩ := exists_unitary_extension M hfM (mul_mem haM (star_mem hcM))
    hf hfin (final_isProjection hp hci) (final_isProjection hp ha) h1 h2
    (by rw [← mul_assoc,hfc]) (by rw [← mul_assoc,hfa])
  have hfU : f*U=U := hUo ▸ final_fix hf hUi
  have hUca : U*c=a := by
    calc
      _ = U*((c*star c)*c) := congrArg (U*·) (final_fix hp hci).symm
      _ = a := by rw [← mul_assoc,hUc,mul_assoc,hci,haa]
  refine ⟨U*b,mul_mem hUM hbM,?_,?_,?_⟩
  · rw [star_mul]
    calc
      _ = star b*((star U*U)*b) := by simp only [mul_assoc]
      _ = q := by rw [hUi,hfb,hbi]
  · rw [← mul_assoc,hfU]
  · exact (mul_assoc U b p).trans hUca

/-- The projection limit embeds into the same finite target. A WOT
limit suffices, so either strong convergence or the usual increasing
projection supremum may supply the stated convergence premise. -/
theorem subequiv_of_increasing (M : VonNeumannAlgebra H) (P : ℕ → Op) {p f : Op}
    (hfM : f ∈ M) (hPM : ∀ n, P n ∈ M) (hP : ∀ n, IsStarProjection (P n))
    (hp : IsStarProjection p) (hf : IsStarProjection f) (hfin : IsFinite M f)
    (hinc : ∀ m n, m ≤ n → P n * P m = P m) (hbound : ∀ n, p * P n = P n)
    (hlim : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (P n)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM p))) (hsub : ∀ n, Subequiv M (P n) f) :
    Subequiv M p f := by
  classical
  let D (n : ℕ) := {a : Op // a ∈ M ∧ star a*a=P n ∧ f*a=a}
  have hsucc (n : ℕ) (a : D n) : ∃ b : D (n+1), b.val * P n = a.val := by
    obtain ⟨b,hbM,hbi,hbf,hba⟩ := extend_step M hfM (hPM n) (hP n) hf hfin
      (hinc n (n+1) (Nat.le_succ n)) a.property.1 a.property.2.1 a.property.2.2 (hsub (n+1))
    exact ⟨⟨b,hbM,hbi,hbf⟩,hba⟩
  obtain ⟨a₀,h₀M,h₀i,h₀f⟩ := hsub 0
  let a (n : ℕ) : D n := Nat.rec (motive := D) ⟨a₀,h₀M,h₀i,h₀f⟩
    (fun k v => (hsucc k v).choose) n
  have haS (n : ℕ) : (a (n+1)).val*P n=(a n).val := (hsucc n (a n)).choose_spec
  have ha (n : ℕ) : (a n).val * P n = (a n).val := mul_initial_eq_self (hP n) (a n).property.2.1
  have hcoh (n m : ℕ) (hnm : n ≤ m) : (a m).val * P n = (a n).val := by
    induction m, hnm using Nat.le_induction with
    | base => exact ha n
    | succ k hk ih =>
      calc
        _ = (a (k+1)).val*(P k*P n) := congrArg ((a (k+1)).val*·) (hinc n k hk).symm
        _ = _ := by rw [← mul_assoc,haS,ih]
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  let A (n : ℕ) : WOp := ContinuousLinearMapWOT.ofCLM (a n).val
  have hball : {T : WOp | T.toCLM ∈ M ∧ ‖T.toCLM-(0 : WOp).toCLM‖ ≤ 1} ∈ Ultrafilter.map A u := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.Eventually.of_forall
    intro n
    refine ⟨(a n).property.1,?_⟩
    have h := (hP n).norm_le
    rw [← (a n).property.2.1,CStarRing.norm_star_mul_self] at h
    change ‖(a n).val-0‖ ≤ 1
    rw [sub_zero]
    nlinarith [norm_nonneg (a n).val]
  obtain ⟨v,hv,hL⟩ := IsCompact.ultrafilter_le_nhds'
    (ExpectationGapWOT.isCompact_vonNeumann_ball M (0 : WOp) 1) (Ultrafilter.map A u) hball
  let V : Op := v.toCLM
  change Tendsto A (u : Filter ℕ) (𝓝 v) at hL
  have constR {b d : Op} (h : ∀ᶠ n in (u : Filter ℕ), (a n).val*b=d) : V*b=d := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hL.mul_const (ContinuousLinearMapWOT.ofCLM b))
    exact tendsto_const_nhds.congr' (h.mono fun n hn => congrArg ContinuousLinearMapWOT.ofCLM hn.symm)
  have hVp : V*p=V := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hL.mul_const (ContinuousLinearMapWOT.ofCLM p))
    apply hL.congr'
    apply Filter.Eventually.of_forall
    intro n
    have hPn : P n * p=P n := by
      simpa only [star_mul,hp.isSelfAdjoint.star_eq,(hP n).isSelfAdjoint.star_eq]
        using congrArg star (hbound n)
    apply congrArg ContinuousLinearMapWOT.ofCLM
    calc
      _ = (a n).val*(P n*p) := by rw [hPn,ha]
      _ = (a n).val*p := by rw [← mul_assoc,ha]
  have htail (n : ℕ) : ∀ᶠ m in (u : Filter ℕ), n ≤ m := Ultrafilter.of_le atTop (eventually_ge_atTop n)
  have hVn (n : ℕ) : V*P n=(a n).val := constR ((htail n).mono
    fun m hm => hcoh n m hm)
  have hVn' (n : ℕ) : star V*(a n).val=P n := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hL.star.mul_const (ContinuousLinearMapWOT.ofCLM (a n).val))
    apply tendsto_const_nhds.congr'
    apply (htail n).mono
    intro m hm
    apply congrArg ContinuousLinearMapWOT.ofCLM
    symm
    calc
      _ = star (a m).val*((a m).val*P n) := congrArg (star (a m).val*·) (hcoh n m hm).symm
      _ = P n := by rw [← mul_assoc,(a m).property.2.1,hinc n m hm]
  have hi : (star V*V)*p=p := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hlim.const_mul (ContinuousLinearMapWOT.ofCLM (star V*V)))
    apply hlim.congr'
    apply Filter.Eventually.of_forall
    intro n
    apply congrArg ContinuousLinearMapWOT.ofCLM
    symm
    change (star V*V)*P n=P n
    rw [mul_assoc,hVn,hVn']
  have ho : f*V=V := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    apply tendsto_nhds_unique (hL.const_mul (ContinuousLinearMapWOT.ofCLM f))
    apply hL.congr'
    apply Filter.Eventually.of_forall
    exact fun n => congrArg ContinuousLinearMapWOT.ofCLM (a n).property.2.2.symm
  rw [mul_assoc,hVp] at hi
  exact ⟨V,hv.1,hi,ho⟩

end ExpectationGap.FiniteIncreasingComparison
#print axioms ExpectationGap.FiniteIncreasingComparison.subequiv_of_increasing
