import FiniteBranchCornerExpectation
noncomputable section
open ExpectationGap.Statement
namespace Candidate2FlattenTransport
set_option maxHeartbeats 1000000 in
theorem transport_expectation
    {A B S : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra S]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder S] [StarOrderedRing S]
    (i : B →⋆ₐ[ℂ] A) (j : S →⋆ₐ[ℂ] A) (f : B →⋆ₐ[ℂ] S)
    (hf : Function.Bijective f) (hij : ∀ b, j (f b) = i b)
    (E : A →L[ℂ] B) (hE : IsExpectation i E) :
    IsExpectation j ((boundedInclusion f hf.1).comp E) := by
  let F := (boundedInclusion f hf.1).comp E
  obtain ⟨⟨cp,hcp⟩,hfix,hL,hR⟩ := hE
  have hpos (a : A) (ha : 0 ≤ a) : 0 ≤ F a := by
    have he : cp a = E a := LinearMap.congr_fun hcp a
    exact map_nonneg f (he ▸ map_nonneg cp ha)
  have hfix' (s : S) : F (j s) = s := by
    obtain ⟨b,rfl⟩ := hf.2 s
    change f (E (j (f b))) = f b
    rw [hij, hfix]
  have hL' (s : S) (a : A) : F (j s * a) = s * F a := by
    obtain ⟨b,rfl⟩ := hf.2 s
    change f (E (j (f b) * a)) = f b * f (E a)
    rw [hij, hL, map_mul]
  have hR' (s : S) (a : A) : F (a * j s) = F a * s := by
    obtain ⟨b,rfl⟩ := hf.2 s
    change f (E (a * j (f b))) = f (E a) * f b
    rw [hij, hR, map_mul]
  exact ⟨Candidate2BimoduleCP.exists_cp_of_positive_bimodule j F hpos hL' hR', hfix', hL', hR'⟩


end Candidate2FlattenTransport
#print axioms Candidate2FlattenTransport.transport_expectation
