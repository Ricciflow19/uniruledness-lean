import Uniruledness.AppendixA.AffineChartVanishingOrders
import Uniruledness.AppendixA.ToricBoundaryPrimes
import Uniruledness.AppendixA.ToricSmooth

/-!
# Orders of a torus character along the boundary
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (K : Type u) [Field K]

local instance characterOrder_integral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance characterOrder_noetherian : IsLocallyNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  exact LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)

local instance characterOrder_torusImmersion : IsOpenImmersion (torusInclusion K) :=
  torusInclusion_isOpenImmersion K

local instance characterOrder_chartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

local instance characterOrder_faceIntegral (s : Finset (Fin 6)) : IsIntegral (faceScheme K s) :=
  faceScheme_isIntegral K s

set_option backward.isDefEq.respectTransparency false in
/-- The order of a regular chart monomial is its weight on the ray. -/
theorem chartMonomial_order_ray (i : MaximalChart) (k : Fin 3)
    (m : characterMonoid (chartFacets i)) {c : K} (hc : c ≠ 0) :
    Scheme.ord (affineChartFunctionFieldMap (maximalChartInclusion K i)
      (AddMonoidAlgebra.single m c)) (toricRayPrime K (chartFacet i k)) =
      rayPairing (chartFacet i k) m := by
  let a := chartFacet i k
  have ha : a ∈ chartFacets i := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  let r := rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let n := (rayPairing a m).toNat
  have hn : (n : ℤ) = rayPairing a m := Int.toNat_of_nonneg (m.property _ ha)
  have hWeight (b : Fin 6) (hb : b ∈ chartFacets i) :
      rayPairing b ((m : Character) - n • (r : Character)) =
        if b = a then 0 else rayPairing b m := by
    rw [map_sub, map_nsmul, rayExponent_pairing Finset.Subset.rfl a hb, nsmul_eq_mul, hn]
    split_ifs with h
    · simp [h]
    · simp
  let t : characterMonoid (chartFacets i) := ⟨(m : Character) - n • (r : Character), by
    intro b hb
    rw [hWeight b hb]
    split
    · exact le_rfl
    · exact m.property b hb⟩
  have ht : rayPairing a t = 0 := by
    change rayPairing a ((m : Character) - n • (r : Character)) = 0
    rw [hWeight a ha, if_pos rfl]
  have hExponent : n • r + t = m := by
    apply Subtype.ext
    change n • (r : Character) + ((m : Character) - n • (r : Character)) = m
    abel
  let z := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let y : ChartRing K (chartFacets i) := AddMonoidAlgebra.single t c
  have hMonomial : z ^ n * y = AddMonoidAlgebra.single m c := by
    change AddMonoidAlgebra.single r (1 : K) ^ n * AddMonoidAlgebra.single t c = _
    rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, hExponent,
      one_mul]
  let f := maximalChartInclusion K i
  let p := chartRayPrime K i a ha
  let g := (affineChartFunctionFieldMap f).hom
  have hz : z ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  have hg {v : ChartRing K (chartFacets i)} (hv : v ≠ 0) : g v ≠ 0 :=
    fun h => hv (affineChartFunctionFieldMap_injective f (h.trans g.map_zero.symm))
  have hUnit : y ∉ p.asIdeal := chartMonomial_not_mem_rayPrime_of_pairing_zero K i k t hc ht
  have hRay := affineChartFunctionFieldMap_order_eq_one f p z hz rfl
  have hZero := affineChartFunctionFieldMap_order_eq_zero f p y hUnit
  change Scheme.ord (g (AddMonoidAlgebra.single m c)) (toricRayPrime K a) = rayPairing a m
  rw [toricRayPrime_eq_image K i a ha]
  change Scheme.ord (g (AddMonoidAlgebra.single m c)) (f p) = rayPairing a m
  change Scheme.ord (g z) (f p) = 1 at hRay
  change Scheme.ord (g y) (f p) = 0 at hZero
  rw [← hMonomial, g.map_mul, g.map_pow,
    Scheme.ord_mul (pow_ne_zero _ (hg hz)) (hg (AddMonoidAlgebra.single_ne_zero.mpr hc)),
    Scheme.ord_pow, hRay, hZero]
  simpa using hn

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero scalar times a Laurent character has the ray pairing as its order of vanishing. -/
theorem torusMonomial_order_ray (m : characterMonoid (∅ : Finset (Fin 6))) {c : K}
    (hc : c ≠ 0) (a : Fin 6) :
    Scheme.ord (affineChartFunctionFieldMap (torusInclusion K) (AddMonoidAlgebra.single m c))
      (toricRayPrime K a) = rayPairing a m := by
  obtain ⟨i, hi⟩ := exists_maximalChart_ray a
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  let hs : (∅ : Finset (Fin 6)) ⊆ chartFacets i := Finset.empty_subset _
  obtain ⟨n, hn⟩ := exists_add_faceDenominator_mem (Finset.Subset.rfl : chartFacets i ⊆ _) m.property
  let v : characterMonoid (chartFacets i) :=
    ⟨n • faceDenominator i ∅, (characterMonoid _).nsmul_mem
      (faceDenominator_mem (Finset.Subset.rfl : chartFacets i ⊆ _) _) _⟩
  let u : characterMonoid (chartFacets i) := ⟨(m : Character) + v, hn⟩
  let f := maximalChartInclusion K i
  let g := (affineChartFunctionFieldMap f).hom
  let j := (affineChartFunctionFieldMap (torusInclusion K)).hom
  let p := CommRingCat.ofHom (restrictChartRing K hs).toRingHom
  letI : IsOpenImmersion (Spec.map p) :=
    faceMap_isOpenImmersion K (Finset.Subset.rfl : chartFacets i ⊆ _) hs
  have he := affineChartFunctionFieldMap_restrict f p (torusInclusion K) (faceMap_empty_comp K i)
  have hRestrict (s : ChartRing K (chartFacets i)) : j (restrictChartRing K hs s) = g s :=
    congrArg (fun q : CommRingCat.of (ChartRing K (chartFacets i)) ⟶
      (toricScheme K).functionField => q s) he
  have hExponent : m + restrictCharacter hs v = restrictCharacter hs u := Subtype.ext rfl
  let x : ChartRing K (chartFacets i) := AddMonoidAlgebra.single u c
  let y : ChartRing K (chartFacets i) := AddMonoidAlgebra.single v 1
  have hProd : AddMonoidAlgebra.single m c * restrictChartRing K hs y =
      restrictChartRing K hs x := by
    simp only [x, y, restrictChartRing_single, AddMonoidAlgebra.single_mul_single, hExponent, mul_one]
  have hNonzero {s : ChartRing K (chartFacets i)} (h : s ≠ 0) : g s ≠ 0 :=
    fun e => h (affineChartFunctionFieldMap_injective f (e.trans g.map_zero.symm))
  have hx : g x ≠ 0 := hNonzero (AddMonoidAlgebra.single_ne_zero.mpr hc)
  have hy : g y ≠ 0 := hNonzero (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero)
  have hFraction : j (AddMonoidAlgebra.single m c) = g x / g y := by
    apply (eq_div_iff hy).mpr
    rw [← hRestrict y, ← j.map_mul, hProd, hRestrict x]
  let a := chartFacet i k
  change Scheme.ord (j (AddMonoidAlgebra.single m c)) (toricRayPrime K a) = rayPairing a m
  rw [hFraction, Scheme.ord_div _ hx hy]
  have hU : Scheme.ord (g x) (toricRayPrime K a) = rayPairing a u :=
    chartMonomial_order_ray K i k u hc
  have hV : Scheme.ord (g y) (toricRayPrime K a) = rayPairing a v :=
    chartMonomial_order_ray K i k v one_ne_zero
  rw [hU, hV]
  change rayPairing a ((m : Character) + v) - rayPairing a v = rayPairing a m
  rw [map_add, add_sub_cancel_right]

end Uniruledness.AppendixA
