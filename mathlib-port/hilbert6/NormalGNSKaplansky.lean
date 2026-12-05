import NormalGNSRange
import MathlibExt.Analysis.CStarAlgebra.BicommutantStrongClosure
import MathlibExt.Analysis.CStarAlgebra.KaplanskyDensity

/-!
# The bounded density input for a faithful normal cyclic representation

The original upstream proofs of strong bicommutant density and unit-ball
Kaplansky density are used here. The only change of topology is from the
strong operator topology to the weak operator topology. Rescaling gives
the exact radius of the target operator; a zero radius is handled directly.
-/

noncomputable section
open Set Topology
open scoped InnerProductSpace PointwiseConvergenceCLM

namespace Candidate2NormalGNS

open ExpectationGap.ConcreteVectorState
open MathlibExt.Analysis.CStarAlgebra
open MathlibExt.Analysis.CStarAlgebra.KaplanskyDensityWanted (toBounded kaplansky_density_theorem)

attribute [local instance] cstarAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def intoSOT (A : H →L[ℂ] H) : H →Lₚₜ[ℂ] H :=
  ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) H {s : Set H | Finite s} A

@[simp] private theorem toBounded_intoSOT (A : H →L[ℂ] H) : toBounded (intoSOT A) = A :=
  LinearEquiv.symm_apply_apply _ A

@[simp] private theorem intoSOT_toBounded (A : H →Lₚₜ[ℂ] H) : intoSOT (toBounded A) = A :=
  LinearEquiv.apply_symm_apply _ A

/-- The identity on bounded operators is continuous from SOT to WOT. -/
theorem continuous_SOT_to_WOT :
    Continuous (fun T : H →Lₚₜ[ℂ] H => ContinuousLinearMapWOT.ofCLM (toBounded T)) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  exact continuous_const.inner (continuous_eval_const x)

/-- The ATLAS unit-ball theorem in the exact bounded-operator realisation used here. -/
theorem sot_closure_unit_ball_of_bicommutant
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (hn : ‖T‖ ≤ 1) :
    intoSOT T ∈ closure {x : H →Lₚₜ[ℂ] H | toBounded x ∈ (S : Set (H →L[ℂ] H)) ∧ ‖toBounded x‖ ≤ 1} := by
  rw [kaplansky_density_theorem S]
  refine ⟨?_, by simpa using hn⟩
  have h := bicommutant_mem_strongClosure S T hT
  change intoSOT T ∈ closure (Set.range (fun X : S => intoSOT X.val)) at h
  apply closure_mono _ h
  rintro _ ⟨a, rfl⟩
  simpa only [mem_ofPred_eq, toBounded_intoSOT] using (show a.val ∈ (S : Set (H →L[ℂ] H)) from a.property)

/-- Bicommutant density in WOT, with the approximating ball set to the
norm of the target operator, including norm zero. -/
theorem bounded_bicommutant_density
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →WOT[ℂ] H)
    (hT : T.toCLM ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    T ∈ closure {a : H →WOT[ℂ] H | a.toCLM ∈ S ∧ ‖a.toCLM‖ ≤ ‖T.toCLM‖} := by
  let r := ‖T.toCLM‖
  by_cases h : r = 0
  · have hzero : T.toCLM = 0 := norm_eq_zero.mp h
    apply subset_closure
    change T.toCLM ∈ S ∧ ‖T.toCLM‖ ≤ ‖T.toCLM‖
    exact ⟨hzero ▸ (zero_mem S), le_rfl⟩
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h
  let u : H →L[ℂ] H := (r : ℂ)⁻¹ • T.toCLM
  have hu : u ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :=
    (Subalgebra.centralizer ℂ (Set.centralizer (S : Set (H →L[ℂ] H)))).smul_mem hT (r : ℂ)⁻¹
  have hnu : ‖u‖ ≤ 1 := by
    change ‖(r : ℂ)⁻¹ • T.toCLM‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    change r⁻¹ * r ≤ 1
    exact (inv_mul_cancel₀ h).le
  have hcl := sot_closure_unit_ball_of_bicommutant S hu hnu
  let f : (H →Lₚₜ[ℂ] H) → (H →WOT[ℂ] H) :=
    fun a => (r : ℂ) • ContinuousLinearMapWOT.ofCLM (toBounded a)
  have hf : Continuous f := (continuous_SOT_to_WOT (H := H)).const_smul (r : ℂ)
  have himg := mem_closure_image hf.continuousAt hcl
  have he : f (intoSOT u) = T := by
    apply ContinuousLinearMapWOT.toCLM_injective
    change (r : ℂ) • toBounded (intoSOT u) = T.toCLM
    rw [toBounded_intoSOT]
    simp [u, smul_smul, hrc]
  rw [he] at himg
  apply closure_mono _ himg
  rintro _ ⟨a, ha, rfl⟩
  change (r : ℂ) • toBounded a ∈ S ∧ ‖(r : ℂ) • toBounded a‖ ≤ r
  exact ⟨S.smul_mem ha.1 _, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ha.2⟩

/-- The image of a faithful cyclic representation whose vector functional is
normal is its bicommutant. No density premise remains. -/
theorem bicommutant_eq_range (M : VonNeumannAlgebra K) (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : M.toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology M, inferInstance]
      (fun T : WOTCarrier M => φ (wotToNorm M T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ) :
    Set.centralizer (Set.centralizer (Set.range π)) = Set.range π := by
  apply bicommutant_eq_range_of_bounded_density M π Ω hπ hcyc φ hφ hvec
  exact fun T hT => bounded_bicommutant_density π.range T hT

end Candidate2NormalGNS

#print axioms MathlibExt.Analysis.CStarAlgebra.bicommutant_mem_strongClosure
#print axioms MathlibExt.Analysis.CStarAlgebra.KaplanskyDensityWanted.kaplansky_density_theorem
#print axioms Candidate2NormalGNS.continuous_SOT_to_WOT
#print axioms Candidate2NormalGNS.sot_closure_unit_ball_of_bicommutant
#print axioms Candidate2NormalGNS.bounded_bicommutant_density
#print axioms Candidate2NormalGNS.bicommutant_eq_range
