import Uniruledness.AbelianCover.AffineChartLocalOrder
import Uniruledness.AbelianCover.AffineChartFieldDegree
import Uniruledness.AbelianCover.PolynomialFiberPrimeSums
import Uniruledness.AppendixA.AffineChartRegularFunctions

/-!
# Geometric positive order sums on a finite affine-line chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K S : Type u) [Field K] [CommRing S] [IsDomain S]
  [Algebra K S] [Algebra (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
  [Module.Finite (Polynomial K) S] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (g : X ⟶ Spec (CommRingCat.of K)) (f : Spec (CommRingCat.of S) ⟶ X)
  [IsOpenImmersion f]

set_option backward.isDefEq.respectTransparency false in
/-- The actual chart points of a rational fiber have codimension one. -/
theorem affinePolynomial_fiber_coheight_one (a : K)
    (h : Function.Injective (algebraMap (Polynomial K) S))
    (p : Spec (CommRingCat.of S))
    (hp : algebraMap (Polynomial K) S (Polynomial.X - Polynomial.C a) ∈ p.asIdeal) :
    Order.coheight (f p) = 1 := by
  have hc : Order.coheight (f p) = Order.coheight p := coheight_eq_of_isOpenImmersion (x := p) f
  have hh : p.asIdeal.height = Order.coheight p := idealHeight_eq_coheight (CommRingCat.of S) p
  have h1 : p.asIdeal.height = 1 :=
    finiteDomainPolynomialAlgebra_actual_fiber_height_one K S a h p hp
  exact hc.trans (hh.symm.trans h1)

set_option maxHeartbeats 5000000 in
/-- If the positive orders of a rational function are contained in a
finite affine-line chart on which it is a linear coordinate, their
geometric residue-weighted sum equals the generic rank. -/
theorem affinePolynomial_positiveOrder_sum_eq_rank (a : K)
    (h : Function.Injective (algebraMap (Polynomial K) S))
    (hbase : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K S)))
    (houtside : ∀ x : X, x ∉ Set.range f →
      Scheme.ord (affineChartFunctionFieldMap f
        (algebraMap (Polynomial K) S (Polynomial.X - Polynomial.C a))) x ≤ 0) :
    (∑ᶠ x : X, (g.residueDegree x : ℤ) *
      max (Scheme.ord (affineChartFunctionFieldMap f
        (algebraMap (Polynomial K) S (Polynomial.X - Polynomial.C a))) x) 0) =
      (Module.finrank (Polynomial K) S : ℤ) := by
  classical
  let t := algebraMap (Polynomial K) S (Polynomial.X - Polynomial.C a)
  let v := affineChartFunctionFieldMap f t
  let Q := {p : PrimeSpectrum S // t ∈ p.asIdeal}
  letI : Finite Q := finiteDomainPolynomialAlgebra_actual_fiber_finite K S a h
  letI : Fintype Q := Fintype.ofFinite Q
  let j : Q ↪ X := ⟨fun p => f p.val, fun p q hpq =>
    Subtype.ext (f.isOpenEmbedding.injective hpq)⟩
  let T := Finset.univ.map j
  let w (x : X) : ℤ := (g.residueDegree x : ℤ) * max (Scheme.ord v x) 0
  have ht : t ≠ 0 := by
    intro ht
    have hz : Polynomial.X - Polynomial.C a = 0 := h (ht.trans (map_zero _).symm)
    have hc := congrArg (fun p : Polynomial K => p.coeff 1) hz
    simp at hc
  have hs : Function.support w ⊆ T := by
    intro x hx
    by_contra hT
    apply hx
    by_cases hmem : x ∈ Set.range f
    · obtain ⟨p, rfl⟩ := hmem
      have hp : t ∉ p.asIdeal := by
        intro hp
        apply hT
        exact Finset.mem_map.mpr ⟨⟨p,hp⟩, Finset.mem_univ _, rfl⟩
      have hz := affineChartFunctionFieldMap_order_eq_zero f p t hp
      change (g.residueDegree (f p) : ℤ) * max (Scheme.ord v (f p)) 0 = 0
      rw [show v = affineChartFunctionFieldMap f t from rfl, hz, max_self, mul_zero]
    · change (g.residueDegree x : ℤ) * max (Scheme.ord v x) 0 = 0
      rw [max_eq_right (houtside x hmem), mul_zero]
  change ∑ᶠ x, w x = _
  rw [finsum_eq_sum_of_support_subset w hs, Finset.sum_map]
  have hRank := finiteDomainPolynomialAlgebra_actual_fiber_order_sum_nat K S a h
  have hRankZ := congrArg (fun n : ℕ => (n : ℤ)) hRank
  rw [Nat.cast_sum] at hRankZ
  rw [hRankZ]
  apply Finset.sum_congr rfl
  intro p _
  change (g.residueDegree (f p.val) : ℤ) * max (Scheme.ord v (f p.val)) 0 = _
  have hcodim : Order.coheight (f p.val) = 1 :=
    affinePolynomial_fiber_coheight_one K S f a h p.val p.property
  rw [max_eq_left (affineChartFunctionFieldMap_order_nonneg f p.val t ht),
    affineChartFunctionFieldMap_order_eq_localLength f p.val hcodim t ht,
    affineChart_residueDegree_eq_finrank K S g f hbase p.val]
  change (Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime p.val.asIdeal)) : ℤ) *
      ((Ring.ord (Localization.AtPrime p.val.asIdeal)
        (algebraMap S (Localization.AtPrime p.val.asIdeal) t)).toNat : ℤ) =
    (((Ring.ord (Localization.AtPrime p.val.asIdeal)
        (algebraMap S (Localization.AtPrime p.val.asIdeal) t)).toNat *
      Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime p.val.asIdeal)) : ℕ) : ℤ)
  rw [Nat.cast_mul, mul_comm]

end

end Uniruledness.AbelianCover
