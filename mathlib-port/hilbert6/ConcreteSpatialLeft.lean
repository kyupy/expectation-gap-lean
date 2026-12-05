import AnchoredCentralSupportRow
import NormalGNSRowTransport
import BoundedWOTOperatorNormality
import NormalizeNormalExpectation

/-!
# The actual spatially induced left action from a faithful normal corner

The anchored full row specializes abstract matrix completion to an
actual concrete von Neumann algebra. The supported central compression
of the ambient algebra is represented on the single-axis Hilbert sum,
and the designated diagonal entry is the original corner compression.
-/

noncomputable section

open scoped Classical InnerProductSpace Topology

namespace Candidate2ConcreteSpatialLeft

open ExpectationGap.CentralSupport ExpectationGap.ConcreteVectorState
open Candidate2AlgebraCorner Candidate2AnchoredCentralRow Candidate2Induced
open Candidate2SingleAxisAction Candidate2NormalGNSRow Candidate2BoundedWOTScalar

variable {K H : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] Candidate2Spectral.vonNeumann_isClosed Candidate2Normalize.concreteStarOrderedRing

variable (M : VonNeumannAlgebra K) (p : M.toStarSubalgebra) (hp : IsStarProjection p)

local notation "Z" => carrier M p.val
local notation "P" => corner M p hp
local notation "D" => definingProjection M p hp

private theorem centralCarrier_commute (a : M.toStarSubalgebra) :
    Commute Z a.val :=
  (VonNeumannAlgebra.mem_commutant_iff.mp (carrier_mem_central M p.property).2
    a.val a.property).symm

/-- Central compression as a genuinely multiplicative nonunital representation
into the ambient bounded operators. -/
def centralCarrierHom : M.toStarSubalgebra →⋆ₙₐ[ℂ] (K →L[ℂ] K) where
  toFun a := Z * a.val
  map_zero' := by change Z * 0 = 0; rw [mul_zero]
  map_add' a b := by change Z * (a.val + b.val) = _; rw [mul_add]
  map_smul' c a := by
    change Z * (c • a.val) = c • (Z * a.val)
    exact mul_smul_comm _ _ _
  map_mul' a b := by
    change Z * (a.val * b.val) = (Z * a.val) * (Z * b.val)
    have hC := (centralCarrier_commute M p a).eq
    have hP := (carrier_projection M p.val).isIdempotentElem.eq
    calc
      _ = (Z * Z) * (a.val * b.val) := by rw [hP]
      _ = Z * ((Z * a.val) * b.val) := by simp only [mul_assoc]
      _ = Z * ((a.val * Z) * b.val) := by rw [hC]
      _ = _ := by simp only [mul_assoc]
  map_star' a := by
    change Z * star a.val = star (Z * a.val)
    rw [star_mul, (carrier_projection M p.val).isSelfAdjoint.star_eq]
    exact (centralCarrier_commute M p (star a)).eq

theorem norm_centralCarrierHom_le (a : M.toStarSubalgebra) :
    ‖centralCarrierHom M p a‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (carrier_projection M p.val).norm_le)

theorem carrier_mul_centralCarrierHom (a : M.toStarSubalgebra) :
    Z * centralCarrierHom M p a = centralCarrierHom M p a := by
  change Z * (Z * a.val) = Z * a.val
  rw [← mul_assoc, (carrier_projection M p.val).isIdempotentElem.eq]

theorem continuous_centralCarrierHom_wotBall :
    Continuous (fun X : UnitBall M =>
      ContinuousLinearMapWOT.ofCLM (centralCarrierHom M p (wotToNorm M X.val))) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  change Continuous (fun X : UnitBall M =>
    ⟪y, Z ((wotToNorm M X.val).val x)⟫_ℂ)
  rw [show (fun X : UnitBall M => ⟪y, Z ((wotToNorm M X.val).val x)⟫_ℂ) =
    (fun X : UnitBall M => ⟪(Z).adjoint y, (wotToNorm M X.val).val x⟫_ℂ) from
      funext fun X => ((Z).adjoint_inner_left ((wotToNorm M X.val).val x) y).symm]
  exact ContinuousLinearMapWOT.continuous_inner_apply
    ((continuous_subtype_val : Continuous (fun X : WOTCarrier M => X.val)).comp
      (continuous_subtype_val : Continuous (fun X : UnitBall M => X.val))) x ((Z).adjoint y)

theorem centralCarrierHom_mem (a : M.toStarSubalgebra) :
    centralCarrierHom M p a ∈ M :=
  mul_mem (carrier_mem_central M p.property).1 a.property

/-- The same central compression with its concrete vN algebra codomain. -/
def localized (a : M.toStarSubalgebra) : M.toStarSubalgebra :=
  ⟨centralCarrierHom M p a, centralCarrierHom_mem M p a⟩

/-- The genuine bounded single-axis action on the ℓ²-sum of the corner
GNS Hilbert space. The anchor coefficient compresses by the original
support p, and the action is WOT-continuous on the concrete unit ball. -/
theorem exists_concrete_spatial_left (hp0 : p.val ≠ 0)
    (π : (P).toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hπ : Function.Injective π) (hcyc : DenseRange fun a => π a Ω)
    (φ : (P).toStarSubalgebra →L[ℂ] ℂ)
    (hφ : Continuous[ultraweakTopology (P), inferInstance]
      (fun T : WOTCarrier (P) => φ (wotToNorm (P) T)))
    (hvec : ∀ a, φ a = ⟪Ω, π a Ω⟫_ℂ) :
    ∃ C : Set (K →L[ℂ] K), ∃ i₀ : C, ∃ hC : ∀ i : C, i.val ∈ M,
    ∃ F : M.toStarSubalgebra →⋆ₙₐ[ℂ] (Family C H →L[ℂ] Family C H),
      i₀.val = p.val ∧
      (∀ a, ‖F a‖ ≤ ‖a‖) ∧
      (∀ a i j, block (F a) i j = π (compression M p hp
        ((⟨i.val,hC i⟩ : M.toStarSubalgebra) * localized M p a * star ⟨j.val,hC j⟩))) ∧
      (∀ i j, i ≠ j → block (F 1) i j = 0) ∧
      (∀ a, block (F a) i₀ i₀ = π (compression M p hp a)) ∧
      Continuous (fun X : UnitBall M => ContinuousLinearMapWOT.ofCLM (F (wotToNorm M X.val))) := by
  obtain ⟨C, i₀, hi₀, hmem, hspace, hbound, horth, hsum, hanchor, hcorner⟩ :=
    exists_anchored_row M p hp hp0
  let v (i : C) := rowColumn M p hp i.val
  let a (x : M.toStarSubalgebra) (i j : C) : (P).toStarSubalgebra :=
    ⟨Candidate2PartialRow.entry v (centralCarrierHom M p x) i j, hcorner (localized M p x) i j⟩
  let π₀ := (P).toStarSubalgebra.subtype.toNonUnitalStarAlgHom
  have hπ₀ : Function.Injective π₀ := Subtype.val_injective
  have hπn : PreservesBoundedWOT C π₀ π.toNonUnitalStarAlgHom :=
    faithful_normal_repr_preservesBoundedWOT (P) π Ω hπ hcyc φ hφ hvec
  obtain ⟨F, hF, hblock⟩ :=
    exists_of_concrete_row (centralCarrierHom M p) (norm_centralCarrierHom_le M p)
      π₀ π.toNonUnitalStarAlgHom hπ₀ hπ hπn v hbound horth Z hsum
      (carrier_mul_centralCarrierHom M p) a (fun _ _ _ => rfl)
  refine ⟨C, i₀, hmem, F, hi₀, hF, ?_, ?_, ?_, ?_⟩
  · intro x i j
    rw [hblock]
    apply congrArg π
    apply Subtype.ext
    exact row_entry_eq_compression M p hp ⟨i.val,hmem i⟩ ⟨j.val,hmem j⟩ (localized M p x)
  · intro i j hne
    rw [hblock]
    have hz : a 1 i j = 0 := by
      apply Subtype.ext
      have hunit : centralCarrierHom M p 1 = Z := by change Z * 1 = Z; rw [mul_one]
      change Candidate2PartialRow.entry v (centralCarrierHom M p 1) i j = 0
      rw [hunit]
      unfold Candidate2PartialRow.entry
      change (v i).adjoint.comp ((Z).comp (v j)) = 0
      rw [hspace j]
      exact horth i j hne
    rw [hz, map_zero]
  · intro x
    rw [hblock]
    apply congrArg π
    apply Subtype.ext
    change Candidate2PartialRow.entry v (centralCarrierHom M p x) i₀ i₀ =
      (compression M p hp x).val
    unfold Candidate2PartialRow.entry
    change (rowColumn M p hp i₀.val).adjoint.comp
      ((centralCarrierHom M p x).comp (rowColumn M p hp i₀.val)) = _
    rw [hanchor, ← toRange_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro ξ
    apply Subtype.ext
    change p.val (Z (x.val (ξ : K))) = p.val (x.val (ξ : K))
    have hpz : (p.val : K →L[ℂ] K) * Z = p.val := by
      have h := carrier_mul_self M p.val
      have hp' : IsStarProjection (p.val : K →L[ℂ] K) := hp.map M.toStarSubalgebra.subtype
      simpa only [star_mul, hp'.isSelfAdjoint.star_eq,
        (carrier_projection M p.val).isSelfAdjoint.star_eq] using congrArg star h
    exact congrArg (fun S : K →L[ℂ] K => S (x.val (ξ : K))) hpz
  · apply continuous_concrete_induced_wot_bounded (P) π Ω hπ hcyc φ hφ hvec
      (fun X : UnitBall M => centralCarrierHom M p (wotToNorm M X.val)) 1
      (fun X => (norm_centralCarrierHom_le M p _).trans X.property)
      (continuous_centralCarrierHom_wotBall M p) v hbound
      (fun X i j => a (wotToNorm M X.val) i j) (fun _ _ _ => rfl)
      (fun X => F (wotToNorm M X.val)) (fun X => (hF _).trans X.property)
    exact fun X i j => hblock (wotToNorm M X.val) i j

end Candidate2ConcreteSpatialLeft

#print axioms Candidate2ConcreteSpatialLeft.centralCarrierHom
#print axioms Candidate2ConcreteSpatialLeft.norm_centralCarrierHom_le
#print axioms Candidate2ConcreteSpatialLeft.continuous_centralCarrierHom_wotBall
#print axioms Candidate2ConcreteSpatialLeft.exists_concrete_spatial_left
