import OrdinaryThresholdReduction
import LiteralCornerInclusion

/-! The literal normal theorem suffices for the ordinary threshold and endpoints. -/
noncomputable section
open scoped Topology CStarAlgebra
namespace ExpectationGap.LiteralOrdinaryAdapter
open ConcreteVectorState Candidate2FiniteBranch Candidate2AlgebraCorner OrdinaryCornerInclusion
open OrdinaryThresholdReduction OrdinaryCornerDefectTransfer LiteralCornerInclusion Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
universe u v

def LiteralThreshold (t : Test) : Prop :=
  ∀ {I : Type u} [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (X C : VonNeumannAlgebra I) (hCX : C ≤ X) (W : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra),
    NormalMap X C W → W 1 = 1 → t.defect (literalInclusion C X hCX) (literalInjective C X hCX) W < 2 →
    ∃ E : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra, IsExpectation (literalInclusion C X hCX) E ∧ NormalMap X C E

private theorem literal_solver_for_eq (t : Test) (hN : LiteralThreshold.{u} t)
    {I : Type u} [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (X C : VonNeumannAlgebra I) (hCX : C ≤ X)
    (k : C.toStarSubalgebra →⋆ₐ[ℂ] X.toStarSubalgebra) (hk : Function.Injective k)
    (heq : k = literalInclusion C X hCX) (W : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra)
    (hn : NormalMap X C W) (h1 : W 1 = 1) (hd : t.defect k hk W < 2) :
    ∃ E : X.toStarSubalgebra →L[ℂ] C.toStarSubalgebra, IsExpectation k E := by
  subst k
  obtain ⟨E, hE, _⟩ := hN X C hCX W hn h1 hd
  exact ⟨E, hE⟩

set_option maxHeartbeats 700000 in
theorem criterion_of_literal (t : Test) (hN : LiteralThreshold.{u} t) : CornerCriterion.{u} t := by
  intro I _ _ _ M R hRM e he i X C jC W hW hW1 hd
  exact literal_solver_for_eq t hN X C (literal_corner_le R M hRM e he) jC
    (cornerInclusion_injective M R i e he (literalInjective R M hRM))
    (cornerInclusion_eq_literal R M hRM e he) W hW hW1 hd

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem ordinary_threshold_of_literal (t : Test) (hN : LiteralThreshold.{u} t)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) (hd : t.defect j hj T < 2) :
    ∃ E : A →L[ℂ] P.toStarSubalgebra, IsExpectation j E :=
  ordinary_threshold_of_corner_criterion t (criterion_of_literal t hN) P j hj T hT hd

theorem ordinary_dichotomy_of_literal (t : Test) (hN : LiteralThreshold.{u} t)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    HasDichotomy j (t.defect j hj) (fun _ => True) := by
  have hup := exists_boundedUnital_contractive_opDefect_le_two j hj
  have hstrict (T : A →L[ℂ] P.toStarSubalgebra) (hT : boundedUnital T) (_ : True)
      (hd : t.defect j hj T < 2) : ∃ E : A →L[ℂ] P.toStarSubalgebra, IsExpectation j E ∧ True := by
    have h := ordinary_threshold_of_literal t hN P j hj T hT hd
    exact ⟨h.choose, h.choose_spec, trivial⟩
  cases t with
  | op =>
    exact assemble_opDefect_dichotomy (hj := hj) (fun _ => True) hstrict
      hup.choose hup.choose_spec.1 trivial hup.choose_spec.2.2
  | sym =>
    exact assemble_symDefect_dichotomy (hj := hj) (fun _ => True) hstrict
      hup.choose hup.choose_spec.1 trivial hup.choose_spec.2.2

end ExpectationGap.LiteralOrdinaryAdapter
