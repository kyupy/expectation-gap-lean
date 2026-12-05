import PositiveCompressionDecay
import Mathlib.Algebra.Star.Orthogonal

/-! Positivity, an exhausting orthogonal family and local quadratic
order decay suffice for order decay on the entire effect interval. -/
noncomputable section
open Filter Set
open scoped Topology ComplexOrder

namespace ExpectationGap.PositiveOrthogonalCoverDecay
open PositiveCompressionDecay

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι J : Type*} {l : Filter ι}

theorem tendsto_of_orthogonal_cover (f : A →ₚ[ℂ] ℂ)
    (e : J → A) (hep : ∀ j, IsStarProjection (e j))
    (heortho : Pairwise (fun j k => e j * e k = 0))
    (hmass : HasSum (fun j => f (e j)) (f 1))
    (x : ι → A) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hdec : ∀ j, Tendsto (fun i => f (e j * x i * e j)) l (𝓝 0)) :
    Tendsto (fun i => f (x i)) l (𝓝 0) := by
  classical
  let q (s : Finset J) := ∑ j ∈ s, e j
  have hqp (s : Finset J) : IsStarProjection (q s) := by
    apply IsStarProjection.sum (fun j _ => hep j)
    intro j _ k _ hjk
    exact ⟨by simpa only [(hep k).isSelfAdjoint.star_eq] using heortho hjk,
      by simpa only [(hep k).isSelfAdjoint.star_eq] using heortho hjk.symm⟩
  have hres : Tendsto (fun s : Finset J => f (1-q s)) atTop (𝓝 0) := by
    have hms : Tendsto (fun s : Finset J => ∑ j ∈ s, f (e j)) atTop (𝓝 (f 1)) := hmass
    have ht := hms.const_sub (f 1)
    simpa only [map_sub,q,map_sum,sub_self] using ht
  have hnorm : Tendsto (fun s : Finset J => ‖f (1-q s)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hres.norm
  have ht : Tendsto (fun s : Finset J =>
      2 * (Real.sqrt ‖f (1-q s)‖ * Real.sqrt ‖f 1‖)) atTop (𝓝 0) := by
    have hroot := (Real.continuous_sqrt.tendsto 0).comp hnorm
    have hroot' : Tendsto (fun s : Finset J => Real.sqrt ‖f (1-q s)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def,norm_zero,Real.sqrt_zero] using hroot
    simpa only [zero_mul,mul_zero] using (hroot'.mul_const (Real.sqrt ‖f 1‖)).const_mul 2
  refine tendsto_of_approximating_compressions f x hx hx1 fun ε hε => ?_
  obtain ⟨s,hs⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨q s,(hqp s).nonneg,sub_nonneg.mp (hqp s).one_sub.nonneg,hs,?_⟩
  have hh (j : J) (_ : j ∈ s) :=
    (show Tendsto (fun i => f (star (e j) * x i * e j)) l (𝓝 0) by
      simpa only [(hep j).isSelfAdjoint.star_eq] using hdec j)
  have hfin := tendsto_conjugate_finset f x hx s e hh
  change Tendsto (fun i => f (star (q s) * x i * q s)) l (𝓝 0) at hfin
  simpa only [(hqp s).isSelfAdjoint.star_eq] using hfin

end ExpectationGap.PositiveOrthogonalCoverDecay
#print axioms ExpectationGap.PositiveOrthogonalCoverDecay.tendsto_of_orthogonal_cover
