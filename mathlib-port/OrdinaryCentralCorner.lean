import ConcreteCornerAlgebra
import OrdinaryKernelSupport

noncomputable section
open scoped CStarAlgebra Topology

namespace ExpectationGap.OrdinaryCentralCorner
open Candidate2AlgebraCorner
open ExpectationGap.ConcreteVectorState
attribute [local instance] cstarAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 1400000 in
/-- The complement of the kernel projection realizes the concrete quotient,
with its true corner unit and norms. -/
theorem exists_corner_equiv_of_normal_surjection
    (S : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (ρ : S.toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra)
    (hn : Continuous[ultraweakTopology S, ultraweakTopology P]
      (fun t : WOTCarrier S => normToWOT P (ρ (wotToNorm S t))))
    (hsur : Function.Surjective ρ) :
    ∃ (e : S.toStarSubalgebra) (he : IsStarProjection e),
      (∀ a, Commute e a) ∧ ρ e = 1 ∧
      ∃ k : (corner S e he).toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra,
        (∀ x, k x = ρ (embedding S e he x)) ∧ (∀ x, ‖k x‖ = ‖x‖) := by
  obtain ⟨z, hz, hzc, hz0, hker⟩ :=
    OrdinaryKernelSupport.exists_central_kernel_projection S P ρ hn
  let e := 1 - z
  have he : IsStarProjection e := hz.one_sub
  have hρe : ρ e = 1 := by simp [e, hz0]
  have hec (a : S.toStarSubalgebra) : Commute e a :=
    (Commute.one_left a).sub_left (hzc a)
  let f : (corner S e he).toStarSubalgebra →⋆ₐ[ℂ] P.toStarSubalgebra :=
    { toFun := fun x => ρ (embedding S e he x)
      map_one' := by rw [embedding_unit, hρe]
      map_mul' := fun x y => by rw [map_mul, map_mul]
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, map_add]
      map_star' := fun x => by rw [map_star, map_star]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, embedding_unit, hρe] }
  have hf (x : (corner S e he).toStarSubalgebra) : f x = ρ (embedding S e he x) := rfl
  have hfzero (x : (corner S e he).toStarSubalgebra) (h : f x = 0) : x = 0 := by
    let a := embedding S e he x
    have ha : z * a = a := (hker a).mp ((hf x).symm.trans h)
    have hsup : e * a * e = a :=
      (mem_range_embedding_iff S e he a).mp ⟨x, rfl⟩
    have hze : z * e = 0 := hz.mul_one_sub_self
    have ha0 : a = 0 := calc
      a = z * a := ha.symm
      _ = z * (e * a * e) := congrArg (z * ·) hsup.symm
      _ = 0 := by simp only [← mul_assoc, hze, zero_mul]
    exact embedding_injective S e he (ha0.trans (map_zero (embedding S e he)).symm)
  have hf_inj : Function.Injective f := by
    intro x y h
    exact sub_eq_zero.mp (hfzero (x - y) (by rw [map_sub, h, sub_self]))
  have hf_sur : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := hsur b
    refine ⟨compression S e he a, ?_⟩
    rw [hf, embedding_compression, map_mul, map_mul, hρe, one_mul, mul_one, ha]
  let k := StarAlgEquiv.ofBijective f ⟨hf_inj, hf_sur⟩
  exact ⟨e, he, hec, hρe, k, hf, fun x => StarAlgEquiv.norm_map k x⟩

end ExpectationGap.OrdinaryCentralCorner
