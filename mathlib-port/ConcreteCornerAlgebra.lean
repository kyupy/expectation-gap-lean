import CornerCorrespondenceTransport

/-!
# The concrete von Neumann corner on a projection range

For a star projection `p` in a concrete von Neumann algebra `S`, restrict
`S'` to the Hilbert space `pH` and take the commutant there. Extension
by zero on the orthogonal complement is a non-unital star embedding
back into `S`. Its range is exactly the operators `p * a * p` with
`a ∈ S`, and the unit of the corner maps to `p`.

This supplies the concrete algebra needed for pinching on the corners
of a Hilbert correspondence. Absence of nonzero corner-fixed vectors
is still an explicit hypothesis.
-/

noncomputable section

open ContinuousLinearMap
open Candidate2Corner
open scoped InnerProduct InnerProductSpace Pointwise

namespace Candidate2AlgebraCorner

local notation "𝓑(" H ")" => (H →L[ℂ] H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section ProjectionRange

variable (D : HilbertProjection H)

/-- The bounded inclusion of the closed range of a star projection. -/
def includeRange : D.space →L[ℂ] H := D.inclusion.toContinuousLinearMap

/-- Orthogonal projection, with codomain restricted to its range. -/
def toRange : H →L[ℂ] D.space :=
  D.op.codRestrict D.space fun x => (D.vector x).property

@[simp] theorem toRange_apply (x : H) : toRange D x = D.vector x := rfl

@[simp] theorem vector_coe (x : D.space) : D.vector (x : H) = x :=
  Subtype.ext (D.apply_of_range x)

theorem toRange_eq_adjoint : toRange D = (includeRange D)† := by
  apply (eq_adjoint_iff _ _).2
  intro x y
  change ⟪D.op x, (y : H)⟫_ℂ = ⟪x, (y : H)⟫_ℂ
  have hstar : D.op† = D.op := D.projection.isSelfAdjoint.star_eq
  calc
    _ = ⟪x, D.op y⟫_ℂ := by rw [← adjoint_inner_left, hstar]
    _ = _ := by rw [D.apply_of_range y]

/-- Extension by zero on the orthogonal complement of the range. -/
def extendOp (T : 𝓑(D.space)) : 𝓑(H) :=
  includeRange D ∘L T ∘L toRange D

@[simp] theorem extendOp_apply (T : 𝓑(D.space)) (x : H) :
    extendOp D T x = (T (D.vector x) : H) := rfl

@[simp] theorem extendOp_coe (T : 𝓑(D.space)) (x : D.space) :
    extendOp D T (x : H) = (T x : H) := by rw [extendOp_apply, vector_coe]

/-- Compression to the closed range, defined for any ambient operator. -/
def compressOp (T : 𝓑(H)) : 𝓑(D.space) :=
  toRange D ∘L T ∘L includeRange D

@[simp] theorem compressOp_apply (T : 𝓑(H)) (x : D.space) :
    compressOp D T x = D.vector (T x) := rfl

@[simp] theorem compressOp_extendOp (T : 𝓑(D.space)) :
    compressOp D (extendOp D T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  rw [compressOp_apply, extendOp_coe, vector_coe]

theorem extendOp_compressOp (T : 𝓑(H)) : extendOp D (compressOp D T) = D.op * T * D.op := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

@[simp] theorem extendOp_one : extendOp D 1 = D.op := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem extendOp_supported (T : 𝓑(D.space)) :
    D.op * extendOp D T * D.op = extendOp D T := by
  rw [← extendOp_compressOp, compressOp_extendOp]

/-- Multiplicativity and the adjoint identity use the orthogonal range
model. In particular no unitality in the ambient algebra is asserted. -/
def extendHom : 𝓑(D.space) →⋆ₙₐ[ℂ] 𝓑(H) where
  toFun := extendOp D
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_add' T U := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_mul' T U := by
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp, extendOp_apply D U, extendOp_coe, extendOp_apply, mul_apply_eq_comp]
  map_smul' r T := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_star' T := by
    simp only [extendOp, star_eq_adjoint, toRange_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

theorem extendOp_injective : Function.Injective (extendOp D) := by
  intro T U h
  simpa only [compressOp_extendOp] using congrArg (compressOp D) h

private theorem vector_commute {a : 𝓑(H)} (h : Commute a D.op) (x : H) :
    D.vector (a x) = D.onRange a h (D.vector x) := by
  apply Subtype.ext
  change D.op (a x) = a (D.op x)
  exact congrArg (fun T : 𝓑(H) => T x) h.eq.symm

/-- An operator on the range commutes with a restriction precisely when
its zero extension commutes with the original reducing operator. -/
theorem extendOp_commute_iff (T : 𝓑(D.space)) {a : 𝓑(H)} (h : Commute a D.op) :
    Commute (extendOp D T) a ↔ Commute T (D.onRange a h) := by
  constructor
  · intro hc
    change T * D.onRange a h = D.onRange a h * T
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (T (D.onRange a h x) : H) = a (T x)
    have hx := congrArg (fun B : 𝓑(H) => B (x : H)) hc.eq
    change extendOp D T (a x) = a (extendOp D T (x : H)) at hx
    calc
      _ = extendOp D T ((D.onRange a h x : D.space) : H) := (extendOp_coe D T _).symm
      _ = _ := by simpa only [HilbertProjection.coe_onRange, extendOp_coe] using hx
  · intro hc
    change extendOp D T * a = a * extendOp D T
    apply ContinuousLinearMap.ext
    intro x
    change extendOp D T (a x) = a (extendOp D T x)
    rw [extendOp_apply, vector_commute D h, extendOp_apply]
    exact congrArg (fun B : 𝓑(D.space) => (B (D.vector x) : H)) hc.eq

end ProjectionRange

section ConcreteCorner

attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

variable (S : VonNeumannAlgebra H) (p : S.toStarSubalgebra) (hp : IsStarProjection p)

/-- The defining representation's projection onto `pH`. -/
def definingProjection : HilbertProjection H :=
  ⟨p, hp.map S.toStarSubalgebra.subtype⟩

local notation "D" => definingProjection S p hp

theorem commutant_commutes_parent (a : S.commutant.toStarSubalgebra) :
    Commute (a : 𝓑(H)) (p : 𝓑(H)) :=
  ((VonNeumannAlgebra.mem_commutant_iff.mp a.property) (p : 𝓑(H)) p.property).symm

/-- Each element of the ambient commutant restricts to `pH`. -/
def restrictCommutant : S.commutant.toStarSubalgebra →⋆ₐ[ℂ] 𝓑((D).space) :=
  (D).restrictAction S.commutant.toStarSubalgebra.subtype.toNonUnitalStarAlgHom
    (commutant_commutes_parent S p) (by simp)

/-- The concrete corner is the commutant of the restricted commutant. -/
def corner : VonNeumannAlgebra (D).space where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (restrictCommutant S p hp))
  centralizer_centralizer' :=
    Set.centralizer_centralizer_centralizer
      (Set.range (restrictCommutant S p hp) ∪ star (Set.range (restrictCommutant S p hp)))

/-- The bicommutant equality of the ambient algebra characterizes the
corner as exactly the operators on the range whose zero extensions
belong to the ambient von Neumann algebra. -/
theorem mem_corner_iff_extend (T : 𝓑((D).space)) :
    T ∈ corner S p hp ↔ extendOp D T ∈ S := by
  have hs : extendOp D T ∈ S ↔ ∀ g ∈ S.commutant, g * extendOp D T = extendOp D T * g := by
    simpa only [S.commutant_commutant] using
      (VonNeumannAlgebra.mem_commutant_iff (S := S.commutant) (z := extendOp D T))
  have hc (g : S.commutant.toStarSubalgebra) :
      Commute (extendOp D T) (g : 𝓑(H)) ↔ Commute T (restrictCommutant S p hp g) :=
    extendOp_commute_iff D T (commutant_commutes_parent S p g)
  change T ∈ StarSubalgebra.centralizer ℂ (Set.range (restrictCommutant S p hp)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff, hs]
  constructor
  · intro h g hg
    let g' : S.commutant.toStarSubalgebra := ⟨g, hg⟩
    exact ((hc g').mpr (h _ ⟨g', rfl⟩).1.symm).eq.symm
  · intro h
    rintro _ ⟨g, rfl⟩
    have hm (g : S.commutant.toStarSubalgebra) :
        restrictCommutant S p hp g * T = T * restrictCommutant S p hp g :=
      ((hc g).mp (h _ g.property).symm).eq.symm
    refine ⟨hm g, ?_⟩
    rw [← map_star]
    exact hm (star g)

/-- The corner embedding is a non-unital star algebra homomorphism to
`S`. It is literally extension by zero in the defining representation. -/
def embedding : (corner S p hp).toStarSubalgebra →⋆ₙₐ[ℂ] S.toStarSubalgebra :=
  ((extendHom D).comp (corner S p hp).toStarSubalgebra.subtype.toNonUnitalStarAlgHom).codRestrict
    S.toStarSubalgebra.toNonUnitalStarSubalgebra
    fun T => (mem_corner_iff_extend S p hp T).mp T.property

@[simp] theorem embedding_coe (T : (corner S p hp).toStarSubalgebra) :
    (embedding S p hp T : 𝓑(H)) = extendOp D (T : 𝓑((D).space)) := rfl

@[simp] theorem embedding_unit : embedding S p hp 1 = p :=
  Subtype.ext (extendOp_one D)

theorem embedding_injective : Function.Injective (embedding S p hp) := by
  intro T U h
  exact Subtype.ext (extendOp_injective D (congrArg Subtype.val h))

theorem norm_embedding (T : (corner S p hp).toStarSubalgebra) :
    ‖embedding S p hp T‖ = ‖T‖ :=
  NonUnitalStarAlgHom.norm_map _ (embedding_injective S p hp) T

/-- Compress an ambient element to the concrete corner; this compression
need not be multiplicative. -/
def compression (a : S.toStarSubalgebra) : (corner S p hp).toStarSubalgebra :=
  ⟨compressOp D a, (mem_corner_iff_extend S p hp _).2 (by
    rw [extendOp_compressOp]
    exact (p * a * p).property)⟩

@[simp] theorem embedding_compression (a : S.toStarSubalgebra) :
    embedding S p hp (compression S p hp a) = p * a * p :=
  Subtype.ext (extendOp_compressOp D a)

@[simp] theorem compression_embedding (T : (corner S p hp).toStarSubalgebra) :
    compression S p hp (embedding S p hp T) = T :=
  Subtype.ext (compressOp_extendOp D T)

theorem mem_range_embedding_iff (a : S.toStarSubalgebra) :
    a ∈ Set.range (embedding S p hp) ↔ p * a * p = a := by
  constructor
  · rintro ⟨T, rfl⟩
    exact Subtype.ext (extendOp_supported D T)
  · intro h
    exact ⟨compression S p hp a, (embedding_compression S p hp a).trans h⟩

/-- In particular the exact image of the embedding is the algebraic corner
`pSp`, with its usual operator norm and involution. -/
theorem range_embedding :
    Set.range (embedding S p hp) = Set.range (fun a : S.toStarSubalgebra => p * a * p) := by
  ext a
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨embedding S p hp T,
      (mem_range_embedding_iff S p hp _).mp ⟨T, rfl⟩⟩
  · rintro ⟨a, rfl⟩
    exact ⟨compression S p hp a, embedding_compression S p hp a⟩

end ConcreteCorner


section Pinch

attribute [local instance] Candidate2Spectral.vonNeumann_isClosed

open Candidate2Refinement MulOpposite

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (S : VonNeumannAlgebra H) (L : S.toStarSubalgebra →⋆ₐ[ℂ] 𝓑(K))
  (R : S.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] 𝓑(K))
  (hcomm : ∀ a b, Commute (L a) (R b))

/-- The explicit analytic hypothesis: no nonzero vector in the double
corner is fixed by the conjugation action of all its unitaries. It is
stated on the ambient correspondence using the concrete embedding. -/
def NoCornerFixed (p : S.toStarSubalgebra) (hp : IsStarProjection p) : Prop :=
  ∀ z : K, L p z = z → R (op p) z = z →
    (∀ u : unitary (corner S p hp).toStarSubalgebra,
      L (embedding S p hp u) z = R (op (embedding S p hp u)) z) → z = 0

include hcomm

/-- The constructed algebra and correspondence supply all corner data
used by the pinching contraction. -/
theorem local_contraction_of_noCornerFixed {p : S.toStarSubalgebra} (hp : IsStarProjection p)
    (hfixed : NoCornerFixed S L R p hp) (x : K) :
    ∃ Q : Cut S.toStarSubalgebra p,
      Q.energy L R (block L R p x) ≤ (15 / 16 : ℝ) * ‖block L R p x‖ ^ 2 := by
  apply local_contraction_of_corner L R hcomm hp (corner S p hp) (embedding S p hp)
    (embedding_unit S p hp) _ x
  intro z hz
  apply Subtype.ext
  change (z : K) = 0
  have hz' := (mem_corner_space_iff L R hcomm hp z).1 z.property
  exact hfixed z hz'.1 hz'.2 (fun u => congrArg Subtype.val (hz u))

/-- Pinching over successive refinements of one fixed partition cannot
have a positive uniform floor if each relevant concrete corner has
no nonzero fixed vector. -/
theorem not_uniform_positive_floor_of_noCornerFixed (B : Partition S.toStarSubalgebra) (x : K)
    {δ : ℝ} (hδ : 0 < δ)
    (hfixed : ∀ C : Partition S.toStarSubalgebra, Refines C B →
      ∀ i : C.I, NoCornerFixed S L R (C.e i) (C.projection i)) :
    ¬ ∀ C : Partition S.toStarSubalgebra, Refines C B → δ ≤ ‖C.diagonal L R x‖ := by
  apply not_uniform_positive_norm_floor B L R hcomm x hδ
  intro C hCB i
  exact local_contraction_of_noCornerFixed S L R hcomm (C.projection i) (hfixed C hCB i) x

end Pinch

end Candidate2AlgebraCorner
