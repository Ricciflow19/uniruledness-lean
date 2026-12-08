import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Uniruledness.AppendixA.BoundaryDivisors
import Uniruledness.AppendixA.ToricOpens
import Uniruledness.AppendixA.ToricSections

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
  exact (PrimeSpectrum.closure_singleton
    (chartRayPrime K i a ha : PrimeSpectrum (ChartRing K (chartFacets i)))).trans
      (PrimeSpectrum.zeroLocus_span _)

/-- The ray prime has codimension one in its affine chart. -/
theorem chartRayPrime_coheight (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    coheight (chartRayPrime K i a ha) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  let p := chartRayPrime K i (chartFacet i k) ha
  refine (idealHeight_eq_coheight (CommRingCat.of (ChartRing K (chartFacets i))) p).symm.trans ?_
  let e := (maximalChartRingEquiv K i).toRingEquiv
  let I := Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)}
  change I.height = 1
  have hmap : I.map e.toRingHom = Ideal.span {MvPolynomial.X k} :=
    rayEquation_span_map_coordinates K i k
  have hprime : (Ideal.span ({MvPolynomial.X k} : Set (MvPolynomial (Fin 3) K))).IsPrime := by
    simpa only [Set.image_singleton] using
      (MvPolynomial.span_X_image_isPrime (R := K) ({k} : Set (Fin 3)))
  refine (e.height_map I).symm.trans ?_
  change (I.map e.toRingHom).height = 1
  rw [hmap]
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

/-- A monomial of weight zero at a ray is a unit at the generic point of its boundary. -/
theorem chartMonomial_not_mem_rayPrime_of_pairing_zero (i : MaximalChart) (k : Fin 3)
    (m : characterMonoid (chartFacets i)) {c : K} (hc : c ≠ 0)
    (hm : rayPairing (chartFacet i k) m = 0) :
    AddMonoidAlgebra.single m c ∉
      Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)} := by
  classical
  let e := maximalChartRingEquiv K i
  let ev : MvPolynomial (Fin 3) K →ₐ[K] K := MvPolynomial.aeval (fun l => if l = k then 0 else 1)
  let d := Finsupp.equivFunOnFinite.symm (chartNatCoordinates i m)
  have hdk : d k = 0 := by
    have h := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (chartNatCoordinates i m)) k
    change d k = (rayPairing (chartFacet i k) m).toNat at h
    simpa [hm] using h
  have hprod : d.prod (fun l n => (if l = k then (0 : K) else 1) ^ n) = 1 := by
    apply Finset.prod_eq_one
    intro l hl
    have hlk : l ≠ k := fun h => (Finsupp.mem_support_iff.mp hl) (h.symm ▸ hdk)
    simp [hlk]
  have hEval : ev (e (AddMonoidAlgebra.single m c)) = c := by
    rw [maximalChartRingEquiv_single K i m c]
    change MvPolynomial.aeval (fun l : Fin 3 => if l = k then (0 : K) else 1)
      (MvPolynomial.monomial d c) = c
    simp [MvPolynomial.aeval_monomial, hprod]
  have hKer : (Ideal.span {MvPolynomial.X k} : Ideal (MvPolynomial (Fin 3) K)) ≤
      RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ev (MvPolynomial.X k) = 0
    simp [ev]
  intro h
  have h' := Ideal.mem_map_of_mem e.toRingHom h
  rw [rayEquation_span_map_coordinates K i k] at h'
  exact hc (hEval.symm.trans (hKer h'))

private theorem faceMonomial_not_mem_rayPrime (i : MaximalChart) {t : Finset (Fin 6)}
    (k : Fin 3) (ht : chartFacet i k ∈ t) :
    faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ _) t ∉
      Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)} := by
  let m : characterMonoid (chartFacets i) :=
    ⟨faceDenominator i t, faceDenominator_mem (Finset.Subset.rfl : chartFacets i ⊆ _) t⟩
  exact chartMonomial_not_mem_rayPrime_of_pairing_zero K i k m one_ne_zero (by
    change rayPairing (chartFacet i k) (faceDenominator i t) = 0
    rw [faceDenominator_pairing (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩), if_pos ht])

private theorem chartRayPrime_mem_commonFace (i : MaximalChart) {t : Finset (Fin 6)}
    (ht : t ⊆ chartFacets i) (a : Fin 6) (ha : a ∈ t) :
    chartRayPrime K i a (ht ha) ∈
      Set.range (faceMap K ht : faceScheme K t → faceScheme K (chartFacets i)) := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (ht ha)
  rw [faceMap_range K (Finset.Subset.rfl : chartFacets i ⊆ _) ht]
  exact faceMonomial_not_mem_rayPrime K i k ha

private theorem chartRayPrime_image_mem_otherChart (i j : MaximalChart) (a : Fin 6)
    (hi : a ∈ chartFacets i) (hj : a ∈ chartFacets j) :
    maximalChartInclusion K i (chartRayPrime K i a hi) ∈ Set.range (maximalChartInclusion K j) := by
  obtain ⟨y, hy⟩ := chartRayPrime_mem_commonFace K i
    (Finset.inter_subset_left : chartFacets i ∩ chartFacets j ⊆ chartFacets i) a
    (Finset.mem_inter.mpr ⟨hi, hj⟩)
  refine ⟨faceMap K Finset.inter_subset_right y, ?_⟩
  have h := congrArg (fun f : faceScheme K (chartFacets i ∩ chartFacets j) ⟶ toricScheme K => f y)
    (commonFace_comp_eq K i j)
  exact h.symm.trans (congrArg (maximalChartInclusion K i) hy)

private theorem chartRayPrime_specializes (i : MaximalChart) (a : Fin 6)
    (ha : a ∈ chartFacets i) {x : toricScheme K} (hx : x ∈ rayBoundarySet K a)
    (hxChart : x ∈ Set.range (maximalChartInclusion K i)) :
    maximalChartInclusion K i (chartRayPrime K i a ha) ⤳ x := by
  obtain ⟨y, rfl⟩ := hxChart
  have hy := (maximalChartInclusion_mem_rayBoundarySet_iff K a i y).mp hx
  have h : chartRayPrime K i a ha ⤳ y :=
    specializes_iff_mem_closure.mpr (by rwa [chartRayPrime_closure K i a ha])
  exact h.map (maximalChartInclusion K i).continuous

/-- The prime points defined on any two charts containing a ray agree in the toric scheme. -/
theorem chartRayPrime_image_eq (i j : MaximalChart) (a : Fin 6)
    (hi : a ∈ chartFacets i) (hj : a ∈ chartFacets j) :
    maximalChartInclusion K i (chartRayPrime K i a hi) =
      maximalChartInclusion K j (chartRayPrime K j a hj) := by
  have hij := chartRayPrime_specializes K i a hi (chartRayPrime_image_mem_boundary K j a hj)
    (chartRayPrime_image_mem_otherChart K j i a hj hi)
  have hji := chartRayPrime_specializes K j a hj (chartRayPrime_image_mem_boundary K i a hi)
    (chartRayPrime_image_mem_otherChart K i j a hi hj)
  exact (hij.antisymm hji).eq

/-- The generic point of the toric boundary of a ray. -/
noncomputable def toricRayPrime (a : Fin 6) : toricScheme K :=
  let i := (exists_maximalChart_ray a).choose
  maximalChartInclusion K i (chartRayPrime K i a (exists_maximalChart_ray a).choose_spec)

theorem toricRayPrime_eq_image (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    toricRayPrime K a = maximalChartInclusion K i (chartRayPrime K i a ha) :=
  chartRayPrime_image_eq K _ i a (exists_maximalChart_ray a).choose_spec ha

theorem toricRayPrime_coheight (a : Fin 6) : coheight (toricRayPrime K a) = 1 :=
  chartRayPrime_image_coheight K _ a (exists_maximalChart_ray a).choose_spec

/-- The closure of each codimension-one ray point is the corresponding boundary. -/
theorem toricRayPrime_closure (a : Fin 6) :
    closure ({toricRayPrime K a} : Set (toricScheme K)) = rayBoundarySet K a := by
  apply le_antisymm
  · apply closure_minimal _ (rayBoundarySet_isClosed K a)
    exact Set.singleton_subset_iff.mpr
      (chartRayPrime_image_mem_boundary K _ a (exists_maximalChart_ray a).choose_spec)
  · intro x hx
    obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective K x
    have hy := (maximalChartInclusion_mem_rayBoundarySet_iff K a i y).mp hx
    have hi : a ∈ chartFacets i := by
      by_contra h
      rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl h] at hy
      exact hy
    rw [toricRayPrime_eq_image K i a hi]
    exact specializes_iff_mem_closure.mp (chartRayPrime_specializes K i a hi hx ⟨y, rfl⟩)

theorem toricRayPrime_mem_boundary_iff (a b : Fin 6) :
    toricRayPrime K a ∈ rayBoundarySet K b ↔ a = b := by
  constructor
  · intro hm
    by_contra hne
    obtain ⟨i, hi⟩ := exists_maximalChart_ray a
    rw [toricRayPrime_eq_image K i a hi, maximalChartInclusion_mem_rayBoundarySet_iff] at hm
    change {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) b} ⊆
      ((chartRayPrime K i a hi : PrimeSpectrum (ChartRing K (chartFacets i))).asIdeal :
        Set (ChartRing K (chartFacets i))) at hm
    have hm' : rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) b ∈
        (chartRayPrime K i a hi : PrimeSpectrum (ChartRing K (chartFacets i))).asIdeal :=
      Set.singleton_subset_iff.mp hm
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact faceMonomial_not_mem_rayPrime K i k (Finset.mem_erase.mpr ⟨hne, hi⟩) hm'
  · rintro rfl
    exact chartRayPrime_image_mem_boundary K _ a (exists_maximalChart_ray a).choose_spec

theorem toricRayPrime_injective : Function.Injective (toricRayPrime K) := by
  intro a b h
  exact (toricRayPrime_mem_boundary_iff K a b).mp
    (h.symm ▸ (toricRayPrime_mem_boundary_iff K b b).mpr rfl)

/-- The generic point is the only codimension-one point in the ray boundary. -/
theorem eq_toricRayPrime_of_mem_boundary (a : Fin 6) (x : toricScheme K)
    (hx : x ∈ rayBoundarySet K a) (hc : coheight x = 1) : x = toricRayPrime K a := by
  have hs : toricRayPrime K a ⤳ x :=
    specializes_iff_mem_closure.mpr ((toricRayPrime_closure K a).symm ▸ hx)
  by_contra hne
  have hlt : x < toricRayPrime K a := by
    apply lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
    intro he
    exact hne ((Scheme.le_iff_specializes.mp he).antisymm hs).eq
  have h := Order.coheight_add_one_le hlt
  rw [toricRayPrime_coheight, hc] at h
  norm_num at h

end Uniruledness.AppendixA
