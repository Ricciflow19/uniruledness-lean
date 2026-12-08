import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# Prime points of the toric boundaries
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry Order TopologicalSpace

universe u

variable (K : Type u) [Field K]

/-- The prime point cut out by a ray equation in a maximal chart that contains the ray. -/
noncomputable def chartRayPrime (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    faceScheme K (chartFacets i) :=
  ⟨Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a},
    rayEquation_span_isPrime K i ha⟩

theorem chartRayPrime_closure (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    closure ({chartRayPrime K i a ha} : Set (faceScheme K (chartFacets i))) =
      chartRayZero K (Finset.Subset.rfl : chartFacets i ⊆ _) a := by
  change closure ({chartRayPrime K i a ha} : Set (PrimeSpectrum (ChartRing K (chartFacets i)))) = _
  rw [PrimeSpectrum.closure_singleton]
  exact PrimeSpectrum.zeroLocus_span _

/-- The ray prime has codimension one in its affine chart. -/
theorem chartRayPrime_coheight (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    coheight (chartRayPrime K i a ha) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  let p := chartRayPrime K i (chartFacet i k) ha
  rw [← idealHeight_eq_coheight (CommRingCat.of (ChartRing K (chartFacets i))) p]
  let e := (maximalChartRingEquiv K i).toRingEquiv
  let I := Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)}
  change I.height = 1
  have hmap : I.map e.toRingHom = Ideal.span {MvPolynomial.X k} :=
    rayEquation_span_map_coordinates K i k
  have hprime : (Ideal.span ({MvPolynomial.X k} : Set (MvPolynomial (Fin 3) K))).IsPrime := by
    simpa only [Set.image_singleton] using
      (MvPolynomial.span_X_image_isPrime (R := K) ({k} : Set (Fin 3)))
  rw [← e.height_map I, hmap]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero k))
    (fun hUnit => hprime.ne_top (Ideal.span_singleton_eq_top.mpr hUnit))

/-- The local prime maps to a codimension-one point of the toric scheme. -/
theorem chartRayPrime_image_coheight (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    coheight (maximalChartInclusion K i (chartRayPrime K i a ha)) = 1 := by
  let _ := maximalChartInclusion_isOpenImmersion K i
  exact (coheight_eq_of_isOpenImmersion (maximalChartInclusion K i)).trans
    (chartRayPrime_coheight K i a ha)

theorem chartRayPrime_image_mem_boundary (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    maximalChartInclusion K i (chartRayPrime K i a ha) ∈ rayBoundarySet K a := by
  apply (maximalChartInclusion_mem_rayBoundarySet_iff K a i _).mpr
  rw [← chartRayPrime_closure K i a ha]
  exact subset_closure (Set.mem_singleton _)

end Uniruledness.AppendixA
