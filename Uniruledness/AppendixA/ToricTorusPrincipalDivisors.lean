import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Uniruledness.AppendixA.AffineChartVanishingOrders
import Uniruledness.AppendixA.PrincipalWeilDivisors
import Uniruledness.AppendixA.ToricDenseTorus
import Uniruledness.AppendixA.ToricSmooth

/-!
# Principal divisors that isolate prime points on the dense torus
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Order

universe u

variable (K : Type u) [Field K]

local instance torusPrincipal_integral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance torusPrincipal_noetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Each codimension-one point of the dense torus is cut out by a principal divisor there. -/
theorem exists_principalWeilDivisor_on_torus (x : toricScheme K)
    (hx : x ∈ Set.range (torusInclusion K)) (hc : coheight x = 1) :
    ∃ g : (toricScheme K).functionFieldˣ, ∀ y ∈ Set.range (torusInclusion K),
      ((principalWeilDivisor (Additive.ofMul g) : AlgebraicCycle.weilDivisors (toricScheme K) ℤ).val y) =
        if y = x then 1 else 0 := by
  let X := toricScheme K
  let A := CommRingCat.of (ChartRing K ∅)
  let f : Spec A ⟶ X := torusInclusion K
  let _ : IsOpenImmersion f := torusInclusion_isOpenImmersion K
  let _ : IsIntegral (Spec A) := faceScheme_isIntegral K ∅
  let _ : UniqueFactorizationMonoid A := torusChart_uniqueFactorization K
  obtain ⟨p, hp⟩ := hx
  change f p = x at hp
  have hpHeight : coheight p = 1 := (coheight_eq_of_isOpenImmersion (x := p) f).symm.trans
    (hp.symm ▸ hc)
  have hpIdeal : p.asIdeal.height = 1 := (idealHeight_eq_coheight A p).trans hpHeight
  obtain ⟨z, hz, hprime⟩ := p.isPrime.exists_mem_prime_of_ne_bot
    (Ideal.ne_bot_of_height_eq_one hpIdeal)
  have hgen := Ideal.eq_span_singleton_of_height_eq_one hpIdeal hz hprime
  have hne : affineChartFunctionFieldMap f z ≠ 0 := by
    intro h
    apply hprime.ne_zero
    apply affineChartFunctionFieldMap_injective f
    exact h.trans (affineChartFunctionFieldMap f).hom.map_zero.symm
  refine ⟨Units.mk0 (affineChartFunctionFieldMap f z) hne, ?_⟩
  intro y hy
  obtain ⟨q, rfl⟩ := hy
  change Scheme.ord (affineChartFunctionFieldMap f z) (f q) = if f q = x then 1 else 0
  have he : f q = x ↔ q = p := by
    rw [← hp]
    exact f.isOpenEmbedding.injective.eq_iff
  by_cases hq : coheight q = 1
  · rw [he]
    exact affineChartFunctionFieldMap_order_eq_indicator f p q z hprime hgen hq
  · have hq' : coheight (f q) ≠ 1 :=
      fun h => hq ((coheight_eq_of_isOpenImmersion (x := q) f).symm.trans h)
    have hne' : f q ≠ x := fun h => hq' (h.symm ▸ hc)
    rw [if_neg hne']
    exact Scheme.ord_eq_zero_of_coheight_neq_one hq' _

end Uniruledness.AppendixA
