import LiteralOrdinaryAdapter

/-! Named operator-norm and symmetry endpoints for integration with a proof
of the normal threshold on literal concrete inclusions. -/
noncomputable section
namespace ExpectationGap.OrdinaryThresholdFromLiteral
open ConcreteVectorState OrdinaryThresholdReduction OrdinaryCornerDefectTransfer
open LiteralOrdinaryAdapter LiteralCornerInclusion Statement
attribute [local instance] cstarAlgebra Candidate2Normalize.concreteStarOrderedRing
universe u v

/-- The integrator supplies this normal theorem; it is not a global axiom. -/
abbrev LiteralNormalThreshold (t : Test) : Prop := LiteralThreshold.{u} t

/-- The legacy spelling for the injectivity of the literal inclusion. -/
theorem originalInclusion_injective {I : Type*} [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] (C X : VonNeumannAlgebra I) (hCX : C ≤ X) :
    Function.Injective (originalInclusion C X hCX) := literalInjective C X hCX

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem ordinary_threshold_of_literal_normal (t : Test) (hN : LiteralNormalThreshold.{u} t)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T : A →L[ℂ] P.toStarSubalgebra) (hT : T 1 = 1) (hd : t.defect j hj T < 2) :
    ∃ E : A →L[ℂ] P.toStarSubalgebra, IsExpectation j E :=
  ordinary_threshold_of_literal t hN P j hj T hT hd

theorem ordinary_op_dichotomy_of_literal_normal (hN : LiteralNormalThreshold.{u} .op)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    HasDichotomy j (opDefect j hj) (fun _ => True) :=
  ordinary_dichotomy_of_literal .op hN P j hj

theorem ordinary_sym_dichotomy_of_literal_normal (hN : LiteralNormalThreshold.{u} .sym)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    HasDichotomy j (symDefect j) (fun _ => True) :=
  ordinary_dichotomy_of_literal .sym hN P j hj

/-- A single checked literal normal theorem on symmetric unitaries suffices
for both ordinary sharp minima. -/
theorem ordinary_both_dichotomies_of_literal_sym_normal (hN : LiteralNormalThreshold.{u} .sym)
    (P : VonNeumannAlgebra K) (j : P.toStarSubalgebra →⋆ₐ[ℂ] A) (hj : Function.Injective j) :
    HasDichotomy j (opDefect j hj) (fun _ => True) ∧
    HasDichotomy j (symDefect j) (fun _ => True) := by
  have hOp : LiteralNormalThreshold.{u} .op := by
    intro I _ _ _ X C hCX T hn h1 hd
    exact hN X C hCX T hn h1
      ((symDefect_le_opDefect (j := literalInclusion C X hCX) (hj := literalInjective C X hCX) T).trans_lt hd)
  exact ⟨ordinary_op_dichotomy_of_literal_normal hOp P j hj,
    ordinary_sym_dichotomy_of_literal_normal hN P j hj⟩

end ExpectationGap.OrdinaryThresholdFromLiteral
