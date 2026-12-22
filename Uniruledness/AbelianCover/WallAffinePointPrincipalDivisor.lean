import Uniruledness.AbelianCover.WallCartierSectionDegree
import Uniruledness.AbelianCover.IsomorphicCurveOrders

/-!
# The principal divisor joining the affine points zero and one of the wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA LaurentPolynomial Classical

noncomputable section

universe u

variable (K : Type u) [Field K] (w : WallIndex)

local instance wallAffinePointIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance wallAffinePointNoetherian : IsNoetherian (wallCurve K w) := by
  letI := wallStructureMap_locallyOfFiniteType K w
  letI := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K w)
  letI := wallCurve_compactSpace K w
  exact AlgebraicGeometry.IsNoetherian.mk
local instance wallAffinePointChart (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e
local instance wallAffinePointLaurentChart : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

/-- The closed point with coordinate one on an affine line. -/
def affineLineOne : Spec (CommRingCat.of (Polynomial K)) :=
  ⟨Ideal.span {Polynomial.X - Polynomial.C 1},
    (Ideal.span_singleton_prime (Polynomial.prime_X_sub_C (1 : K)).ne_zero).mpr
      (Polynomial.prime_X_sub_C (1 : K))⟩

private theorem affineLine_prime_point_order (j : Spec (CommRingCat.of (Polynomial K)) ⟶ wallCurve K w)
    [IsOpenImmersion j] (q p : Spec (CommRingCat.of (Polynomial K))) (a : Polynomial K)
    (ha : Prime a) (hq : q.asIdeal = Ideal.span {a}) :
    Scheme.ord (affineChartFunctionFieldMap j a) (j p) =
      if p = q then 1 else 0 := by
  classical
  by_cases hp : coheight p = 1
  · exact affineChartFunctionFieldMap_order_eq_indicator j q p a ha hq hp
  · have hq₁ : coheight q = 1 := by
      rw [← idealHeight_eq_coheight,hq]
      exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr ha.ne_zero) ha.not_isUnit
    have hne : p ≠ q := fun h => hp (h.symm ▸ hq₁)
    rw [if_neg hne]
    apply Scheme.ord_eq_zero_of_coheight_neq_one
    intro h
    exact hp ((coheight_eq_of_isOpenImmersion j).symm.trans h)

set_option backward.isDefEq.respectTransparency false in
/-- The image of the right Laurent projection is the punctured
affine right chart, just as on the left. -/
theorem wallLaurentRight_range :
    Set.range (wallLaurentProjection K 1) =
      (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) : Set (PrimeSpectrum (Polynomial K))) := by
  let q := Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert.toAlgHom (R := K)).toRingHom)
  have hc : wallLaurentProjection K 1 = q ≫ wallLaurentLeft K := by
    change wallLaurentRight K = q ≫ wallLaurentLeft K
    unfold wallLaurentRight q wallLaurentLeft
    rw [← Spec.map_comp]
    rfl
  letI : IsIso (CommRingCat.ofHom (LaurentPolynomial.invert.toAlgHom (R := K)).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr LaurentPolynomial.invert.bijective
  letI : IsIso q := inferInstance
  have hSurj : Function.Surjective q := q.surjective
  rw [hc,← wallLaurentLeft_range K]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨q x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hSurj y
    exact ⟨x,rfl⟩

/-- At any point outside the first wall chart, the right coordinate
lies in the corresponding prime ideal. -/
theorem wallRightChart_coordinate_mem_of_notMem_left
    (q : Spec (CommRingCat.of (Polynomial K)))
    (h : wallAffineChart K w 1 q ∉ wallAffineCechOpen K w 0) :
    Polynomial.X ∈ q.asIdeal := by
  by_contra hx
  have hmem : q ∈ (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) :
      Set (PrimeSpectrum (Polynomial K))) := hx
  rw [← wallLaurentRight_range K] at hmem
  obtain ⟨z,hz⟩ := hmem
  apply h
  have hcomp (e : Fin 2) : wallAffineChart K w e (wallLaurentProjection K e z) =
      wallLaurentCurveMap K w z := congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
      wallCurve K w => f z) (wallLaurentProjection_comp_affineChart K w e)
  rw [← hz,hcomp 1,← hcomp 0]
  exact ⟨wallLaurentProjection K 0 z,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a wall the rational function t/(t-1) has zero and pole
precisely at the left affine points with coordinates zero and one. -/
theorem wallParameter_zero_one_divisor (y : wallCurve K w) :
    let t : (wallCurve K w).functionField := wallRationalParameter K w
    Scheme.ord (t / (t - 1)) y =
      (if y = wallAffineChart K w 0 (wallChartOrigin K) then 1 else 0) -
      (if y = wallAffineChart K w 0 (affineLineOne K) then 1 else 0) := by
  classical
  let l := wallAffineChart K w 0
  let r := wallAffineChart K w 1
  let t : (wallCurve K w).functionField := wallRationalParameter K w
  let u := affineChartFunctionFieldMap r Polynomial.X
  have hLeft : t = affineChartFunctionFieldMap l Polynomial.X := rfl
  have hRight : u = t⁻¹ := wallAffineChart_coordinate_inv K w
  have ht₁ : t - 1 = affineChartFunctionFieldMap l (Polynomial.X - Polynomial.C 1) := by
    rw [hLeft,map_sub,Polynomial.C_1,map_one]
  have htne : t ≠ 0 := (wallRationalParameter K w).ne_zero
  have ht₁ne : t - 1 ≠ 0 := by
    rw [ht₁]
    intro h
    exact (Polynomial.prime_X_sub_C (1 : K)).ne_zero
      (affineChartFunctionFieldMap_injective l (h.trans (map_zero _).symm))
  have hu₁ : 1 - u = affineChartFunctionFieldMap r (1 - Polynomial.X) := by
    rw [map_sub,map_one]
  have hu₁ne : 1 - u ≠ 0 := by
    rw [hu₁]
    intro h
    have hpoly := affineChartFunctionFieldMap_injective r (h.trans (map_zero _).symm)
    exact (Polynomial.prime_X_sub_C (1 : K)).ne_zero (by
      rw [Polynomial.C_1]
      exact sub_eq_zero.mpr (sub_eq_zero.mp hpoly).symm)
  by_cases hy : y ∈ wallAffineCechOpen K w 0
  · obtain ⟨p,rfl⟩ : ∃ p, l p = y := hy
    change Scheme.ord (t/(t-1)) (l p) =
      (if l p = l (wallChartOrigin K) then 1 else 0) -
      (if l p = l (affineLineOne K) then 1 else 0)
    rw [Scheme.ord_div _ htne ht₁ne,ht₁,hLeft,
      affineLine_prime_point_order K w l (wallChartOrigin K) p Polynomial.X Polynomial.prime_X rfl,
      affineLine_prime_point_order K w l (affineLineOne K) p _
        (Polynomial.prime_X_sub_C (1 : K)) rfl]
    simp only [l.isOpenEmbedding.injective.eq_iff]
  · have hyR : y ∈ wallAffineCechOpen K w 1 := by
      have h : y ∈ iSup (wallAffineCechOpen K w) := by rw [wallAffineCechOpen_iSup K w]; trivial
      obtain ⟨e,he⟩ := TopologicalSpace.Opens.mem_iSup.mp h
      fin_cases e
      · exact (hy he).elim
      · exact he
    obtain ⟨q,rfl⟩ : ∃ q, r q = y := hyR
    have hx := wallRightChart_coordinate_mem_of_notMem_left K w q hy
    have hUnit : (1 - Polynomial.X : Polynomial K) ∉ q.asIdeal := by
      intro h
      have h1 := q.asIdeal.add_mem h hx
      rw [sub_add_cancel] at h1
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hOrd : Scheme.ord (1 - u) (r q) = 0 := hu₁.symm ▸
      affineChartFunctionFieldMap_order_eq_zero r q _ hUnit
    have hRatio : t / (t-1) = 1/(1-u) := by
      apply (div_eq_div_iff ht₁ne hu₁ne).mpr
      rw [mul_sub,mul_one,hRight,mul_inv_cancel₀ htne,one_mul]
    have h₀ : r q ≠ l (wallChartOrigin K) := fun h => hy (h.symm ▸ ⟨wallChartOrigin K,rfl⟩)
    have h₁ : r q ≠ l (affineLineOne K) := fun h => hy (h.symm ▸ ⟨affineLineOne K,rfl⟩)
    change Scheme.ord (t/(t-1)) (r q) = (if r q = l (wallChartOrigin K) then 1 else 0) -
      (if r q = l (affineLineOne K) then 1 else 0)
    rw [hRatio,Scheme.ord_div _ one_ne_zero hu₁ne,hOrd,Scheme.ord_one,if_neg h₀,if_neg h₁]
    simp

end

end Uniruledness.AbelianCover
