import Uniruledness.AbelianCover.ToricRaySurfaceCommonCharts

/-!
# Orders of regular chart monomials on actual ray surfaces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u v

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Plane := MvPolynomial (Fin 2) K

/-- A regular monomial in a maximal chart is the product of powers
of its three ray equations, with exponents equal to the ray pairings. -/
theorem maximalChartMonomial_eq_rayEquation_prod
    (j : MaximalChart) (m : characterMonoid (chartFacets j)) :
    (AddMonoidAlgebra.single m (1 : K) : ChartRing K (chartFacets j)) =
      ∏ t : Fin 3, rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _)
        (chartFacet j t) ^ (rayPairing (chartFacet j t) m).toNat := by
  let E := maximalChartRingEquiv K j
  let s := Finsupp.equivFunOnFinite.symm (chartNatCoordinates j m)
  apply E.injective
  change maximalChartRingEquiv K j (AddMonoidAlgebra.single m 1) =
    maximalChartRingEquiv K j (∏ t : Fin 3, rayEquation K
      (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t) ^
        (rayPairing (chartFacet j t) m).toNat)
  rw [map_prod]
  simp_rw [map_pow,maximalChartRingEquiv_rayEquation]
  rw [maximalChartRingEquiv_single]
  change MvPolynomial.monomial s (1 : K) = _
  rw [MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype]
  · have hS : (s : Fin 3 → ℕ) = chartNatCoordinates j m :=
      Finsupp.equivFunOnFinite.apply_symm_apply _
    simp only [hS]
    rfl
  · intro t
    exact pow_zero _

/-- Every other ray equation in a ray plane chart restricts to one of
its actual polynomial coordinates. -/
theorem rayChartPlaneRingMap_rayEquation_other (j : MaximalChart) (k t : Fin 3) (ht : t ≠ k) :
    ∃ s : Fin 2, rayChartPlaneRingMap K j k
      (rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t)) =
        MvPolynomial.X s := by
  have hSwap : Equiv.swap k 0 t ≠ 0 := by
    intro h
    apply ht
    apply (Equiv.swap k 0).injective
    rw [h,Equiv.swap_apply_left]
  obtain ⟨s,hs⟩ := Fin.exists_succ_eq_of_ne_zero hSwap
  refine ⟨s,?_⟩
  simp only [rayChartPlaneRingMap,AlgHom.comp_apply,AlgHom.restrictScalars_apply,
    AlgEquiv.coe_algHom,rayChartPolynomialEquiv,AlgEquiv.trans_apply,maximalChartRingEquiv_rayEquation]
  change Polynomial.aeval (0 : Plane K)
    (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.rename (Equiv.swap k 0) (MvPolynomial.X t))) = _
  rw [MvPolynomial.rename_X,← hs,MvPolynomial.finSuccEquiv_X_succ,Polynomial.aeval_C]
  rfl

/-- Restricting a nonzero monomial of weight zero on the chosen ray
to that ray surface gives a nonzero polynomial. -/
theorem rayChartPlaneRingMap_monomial_nonzero
    (j : MaximalChart) (k : Fin 3) (m : characterMonoid (chartFacets j))
    (hm : rayPairing (chartFacet j k) m = 0) :
    rayChartPlaneRingMap K j k (AddMonoidAlgebra.single m (1 : K)) ≠ 0 := by
  rw [maximalChartMonomial_eq_rayEquation_prod K j m,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  rw [map_pow]
  by_cases ht : t = k
  · subst t
    rw [hm,Int.toNat_zero,pow_zero]
    exact one_ne_zero
  · obtain ⟨s,hs⟩ := rayChartPlaneRingMap_rayEquation_other K j k t ht
    rw [hs]
    exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)

private theorem scheme_ord_prod_of_nonzero
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) {ι : Type v} (s : Finset ι) (f : ι → X.functionField)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    Scheme.ord (∏ i ∈ s, f i) x = ∑ i ∈ s, Scheme.ord (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.ord_one]
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,Scheme.ord_mul
        (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The order on a genuine affine ray-surface chart of a regular
monomial of ray weight zero is the sum of its weights along the other
coordinate divisors containing the codimension-one point. -/
theorem raySurfaceChart_monomial_order
    {S : Scheme.{u}} [IsIntegral S] [IsNoetherian S]
    (l : Spec (CommRingCat.of (Plane K)) ⟶ S) [IsOpenImmersion l]
    (j : MaximalChart) (k : Fin 3) (m : characterMonoid (chartFacets j))
    (hm : rayPairing (chartFacet j k) m = 0)
    (q : Spec (CommRingCat.of (Plane K))) (hq : coheight q = 1) :
    Scheme.ord (affineChartFunctionFieldMap l
      (rayChartPlaneRingMap K j k (AddMonoidAlgebra.single m (1 : K)))) (l q) =
        ∑ t : Fin 3, if t = k then 0 else if rayChartPlaneRingMap K j k
          (rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t)) ∈ q.asIdeal
          then rayPairing (chartFacet j t) m else 0 := by
  let r := rayChartPlaneRingMap K j k
  let f := (affineChartFunctionFieldMap l).hom
  let z (t : Fin 3) := r (rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t))
  let n (t : Fin 3) := (rayPairing (chartFacet j t) m).toNat
  have hNonzero (t : Fin 3) : f (z t) ^ n t ≠ 0 := by
    by_cases ht : t = k
    · subst t
      change f (z k) ^ (rayPairing (chartFacet j k) m).toNat ≠ 0
      rw [hm,Int.toNat_zero,pow_zero]
      exact one_ne_zero
    · obtain ⟨s,hs⟩ := rayChartPlaneRingMap_rayEquation_other K j k t ht
      have hz : z t ≠ 0 := by
        change r (rayEquation K _ (chartFacet j t)) ≠ 0
        rw [hs]
        exact MvPolynomial.X_ne_zero _
      exact pow_ne_zero _ (fun he => hz (affineChartFunctionFieldMap_injective l (he.trans f.map_zero.symm)))
  rw [maximalChartMonomial_eq_rayEquation_prod K j m]
  change Scheme.ord (f (r (∏ t : Fin 3,
    rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t) ^ n t))) (l q) = _
  rw [map_prod,map_prod]
  simp_rw [map_pow]
  change Scheme.ord (∏ t : Fin 3, f (z t) ^ n t) (l q) = _
  have hProd : Scheme.ord (∏ t : Fin 3, f (z t) ^ n t) (l q) =
      ∑ t : Fin 3, Scheme.ord (f (z t) ^ n t) (l q) :=
    scheme_ord_prod_of_nonzero (l q) Finset.univ (fun t : Fin 3 => f (z t) ^ n t)
      (fun t _ => hNonzero t)
  refine hProd.trans ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [Scheme.ord_pow]
  have hn : (n t : ℤ) = rayPairing (chartFacet j t) m :=
    Int.toNat_of_nonneg (m.property _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩))
  rw [hn]
  by_cases ht : t = k
  · subst t
    rw [hm,zero_mul,if_pos rfl]
  · rw [if_neg ht]
    change rayPairing (chartFacet j t) m * Scheme.ord (f (z t)) (l q) =
      if z t ∈ q.asIdeal then _ else 0
    by_cases hMem : z t ∈ q.asIdeal
    · rw [if_pos hMem]
      obtain ⟨s,hs⟩ := rayChartPlaneRingMap_rayEquation_other K j k t ht
      have hPrime : Prime (z t) := by
        change Prime (r (rayEquation K _ (chartFacet j t)))
        rw [hs]
        exact MvPolynomial.prime_X
      letI : q.asIdeal.IsPrime := q.isPrime
      have hGen := Ideal.eq_span_singleton_of_height_eq_one
        ((idealHeight_eq_coheight _ q).trans hq) hMem hPrime
      have hOrd := affineChartFunctionFieldMap_order_eq_one l q (z t) hPrime.ne_zero hGen
      rw [hOrd,mul_one]
    · rw [if_neg hMem]
      have hOrd := affineChartFunctionFieldMap_order_eq_zero l q (z t) hMem
      rw [hOrd,mul_zero]

end

end Uniruledness.AbelianCover
