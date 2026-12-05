import CentralCarrierRowAlgebra
import CentralSupportSOT
import FiniteBranchAssembly

/-! An actual normally expected corner yields a normally expected nonzero
central summand, using the maximal partial-isometry cover of the central
carrier. No family of coefficients, finite maps, or strong-limit identity
is required as data. -/

noncomputable section
open Filter Topology
open scoped BigOperators
namespace ExpectationGap.CarrierAmplification

open Candidate2AlgebraCorner Candidate2FiniteBranch Candidate2CornerFixed
open CentralCarrierRow CentralSupport
open ConcreteVectorState Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def inducedCorner (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (p : P.toStarSubalgebra)
    (hp : IsStarProjection p) :
    (corner P p hp).toStarSubalgebra →⋆ₐ[ℂ] (corner M (j p) (hp.map j)).toStarSubalgebra :=
  supportedHomIntoCorner M (j p) (hp.map j) (j.toNonUnitalStarAlgHom.comp (embedding P p hp))
    (by change j (embedding P p hp 1) = j p; rw [embedding_unit])

theorem inducedCorner_embed (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (p : P.toStarSubalgebra)
    (hp : IsStarProjection p) (a) :
    embedding M (j p) (hp.map j) (inducedCorner M P j p hp a) = j (embedding P p hp a) :=
  embedding_supportedHom _ _ _ _ _ _

theorem inducedCorner_normal (M : VonNeumannAlgebra H) (P : VonNeumannAlgebra K)
    (j : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra) (hj : NormalMap P M j)
    (p : P.toStarSubalgebra) (hp : IsStarProjection p) :
    NormalMap (corner P p hp) (corner M (j p) (hp.map j)) (inducedCorner M P j p hp) :=
  (normal_compression M (j p) (hp.map j)).comp (hj.comp
    (show NormalMap (corner P p hp) P (embedding P p hp) from continuous_corner_embedding P p hp))

/-- The central carrier as a member of the original smaller algebra. -/
def carrierElement (P : VonNeumannAlgebra K) (p : P.toStarSubalgebra) : P.toStarSubalgebra :=
  ⟨carrier P p.val, (carrier_mem_central P p.property).1⟩

theorem carrierElement_projection (P : VonNeumannAlgebra K) (p : P.toStarSubalgebra) :
    IsStarProjection (carrierElement P p) :=
  ⟨Subtype.ext (carrier_projection P p.val).isIdempotentElem.eq,
    Subtype.ext (carrier_projection P p.val).isSelfAdjoint.star_eq⟩

theorem carrierElement_central (P : VonNeumannAlgebra K) (p a : P.toStarSubalgebra) :
    Commute (carrierElement P p) a :=
  Subtype.ext ((VonNeumannAlgebra.mem_commutant_iff.mp (carrier_mem_central P p.property).2)
    a.val a.property).symm

theorem carrierElement_ne_zero (P : VonNeumannAlgebra K) {p : P.toStarSubalgebra} (h : p ≠ 0) :
    carrierElement P p ≠ 0 := by
  have hp : carrierElement P p * p = p := Subtype.ext (carrier_mul_self P p.val)
  intro he
  rw [he, zero_mul] at hp
  exact h hp.symm

set_option maxHeartbeats 1600000 in
theorem exists_resolving_row (P : VonNeumannAlgebra K) (p : P.toStarSubalgebra)
    (hp : IsStarProjection p) :
    ∃ C : Set (K →L[ℂ] K), ∃ r : Row p C,
      (∀ i, carrierElement P p * r.v i = r.v i) ∧
      ∀ x, Tendsto (fun F : Finset C => (q r F).val x) atTop (𝓝 ((carrierElement P p).val x)) := by
  obtain ⟨C, h, ho, hc⟩ := exists_cover P p.property (hp.map P.toStarSubalgebra.subtype)
  let w (i : C) : P.toStarSubalgebra := ⟨i.val, (h i.val i.property).1⟩
  let z := carrierElement P p
  have hw (i : C) : w i * star (w i) * w i = w i := Subtype.ext (h i.val i.property).2.2.1
  have hw' (i : C) : star (w i) * w i * star (w i) = star (w i) := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star (hw i)
  have hpw (i : C) : p * w i = w i := Subtype.ext (h i.val i.property).2.2.2.1
  have hwz (i : C) : w i * z = w i := Subtype.ext (h i.val i.property).2.2.2.2
  have hor (i k : C) (hik : i ≠ k) : (star (w i) * w i) * (star (w k) * w k) = 0 :=
    Subtype.ext (ho i.property k.property (fun he => hik (Subtype.ext he)))
  let r : Row p C :=
    { v := fun i => star (w i)
      right_support := fun i => by simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star (hpw i)
      cube := fun i => by simpa only [star_star] using hw' i
      orth := fun i k hik => by
        rw [star_star]
        calc
          _ = (w i * (star (w i) * w i)) * ((star (w k) * w k) * star (w k)) := by
            rw [← mul_assoc (w i), hw, hw']
          _ = w i * ((star (w i) * w i) * (star (w k) * w k)) * star (w k) := by simp only [mul_assoc]
          _ = 0 := by rw [hor i k hik, mul_zero, zero_mul] }
  refine ⟨C, r, fun i => ?_, fun x => ?_⟩
  · change z * star (w i) = star (w i)
    have hz : IsSelfAdjoint z := (carrierElement_projection P p).isSelfAdjoint
    simpa only [star_mul, hz.star_eq] using congrArg star (hwz i)
  · have hq (F : Finset C) : (q r F).val = finiteSupport C F := by
      change P.toStarSubalgebra.subtype (∑ i ∈ F, star (w i) * star (star (w i))) = _
      simp only [star_star, map_sum, map_mul, map_star, finiteSupport]
      rfl
    have hs := finiteSupport_tendsto_apply (fun i hi => (h i hi).2.2.1) ho x
    simpa only [hq, hc, carrierElement] using hs

end ExpectationGap.CarrierAmplification
#print axioms ExpectationGap.CarrierAmplification.carrierElement_central
#print axioms ExpectationGap.CarrierAmplification.carrierElement_ne_zero
#print axioms ExpectationGap.CarrierAmplification.exists_resolving_row
