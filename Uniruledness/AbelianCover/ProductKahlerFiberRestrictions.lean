import Uniruledness.AbelianCover.HolomorphicAtlasMapPullbackFunctoriality
import Uniruledness.AbelianCover.ProductHolomorphicAtlas

/-!
# Restriction of product Kähler classes to the factor fibers
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  {s : M → I} (hs : ∀ p, p ∈ (c (s p)).source)
  {t : N → J} (ht : ∀ q, q ∈ (d (t q)).source)

private abbrev A {X T L : Type*} [TopologicalSpace X] [NormedAddCommGroup T] [NormedSpace ℂ T]
    (k : L → OpenPartialHomeomorph X T) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x
local notation "P" => holomorphicProductCharts c d

include hs ht in
private theorem productChart_selector (x : M × N) : x ∈ (P (s x.1, t x.2)).source :=
  ⟨hs x.1, ht x.2⟩

/-- Add the two pullbacks from the factors in degree-two de Rham cohomology. -/
def productDeRhamTwoAssembly :
    AtlasDeRhamTwo c (A c) × AtlasDeRhamTwo d (A d) →ₗ[ℝ] AtlasDeRhamTwo P (A P) :=
  ((holomorphicProductCharts_fst c d hc).deRhamTwoPullback
      (holomorphicProductCharts_transition_analyticAt c d hc hd) hc hs).comp (LinearMap.fst ℝ _ _) +
    ((holomorphicProductCharts_snd c d hd).deRhamTwoPullback
      (holomorphicProductCharts_transition_analyticAt c d hc hd) hd ht).comp (LinearMap.snd ℝ _ _)

/-- Restrict a class to the two fibers through the specified product point. -/
def productDeRhamTwoFiberRestrictions (p : M) (q : N) :
    AtlasDeRhamTwo P (A P) →ₗ[ℝ] (AtlasDeRhamTwo c (A c) × AtlasDeRhamTwo d (A d)) :=
  ((holomorphicProductCharts_leftFiber c d hc q).deRhamTwoPullback hc
    (holomorphicProductCharts_transition_analyticAt c d hc hd) (productChart_selector hs ht)).prod
  ((holomorphicProductCharts_rightFiber c d hd p).deRhamTwoPullback hd
    (holomorphicProductCharts_transition_analyticAt c d hc hd) (productChart_selector hs ht))

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two factor pullbacks form a direct summand, with retraction
given by restriction to the two factor fibers. -/
theorem productDeRhamTwoFiberRestrictions_leftInverse (p : M) (q : N) :
    Function.LeftInverse (productDeRhamTwoFiberRestrictions hc hd hs ht p q)
      (productDeRhamTwoAssembly hc hd hs ht) := by
  let hP := holomorphicProductCharts_transition_analyticAt c d hc hd
  let hp := productChart_selector hs ht
  let fst := holomorphicProductCharts_fst c d hc
  let snd := holomorphicProductCharts_snd c d hd
  let l := holomorphicProductCharts_leftFiber c d hc q
  let r := holomorphicProductCharts_rightFiber c d hd p
  let L := l.deRhamTwoPullback hc hP hp
  let R := r.deRhamTwoPullback hd hP hp
  let C := fst.deRhamTwoPullback hP hc hs
  let D := snd.deRhamTwoPullback hP hd ht
  have eL : L.comp C = LinearMap.id :=
    (HolomorphicAtlasMap.deRhamTwoPullback_comp hc hP hc fst l hp hs).trans
      (HolomorphicAtlasMap.deRhamTwoPullback_id hc (fst.comp l (fun x => (s x.1, t x.2)) hp) hs)
  have eR : R.comp D = LinearMap.id :=
    (HolomorphicAtlasMap.deRhamTwoPullback_comp hd hP hd snd r hp ht).trans
      (HolomorphicAtlasMap.deRhamTwoPullback_id hd (snd.comp r (fun x => (s x.1, t x.2)) hp) ht)
  have eL' : L.comp D = 0 :=
    (HolomorphicAtlasMap.deRhamTwoPullback_comp hc hP hd snd l hp ht).trans
      (HolomorphicAtlasMap.deRhamTwoPullback_const hc hd q (snd.comp l (fun x => (s x.1, t x.2)) hp) ht)
  have eR' : R.comp C = 0 :=
    (HolomorphicAtlasMap.deRhamTwoPullback_comp hd hP hc fst r hp hs).trans
      (HolomorphicAtlasMap.deRhamTwoPullback_const hd hc p (fst.comp r (fun x => (s x.1, t x.2)) hp) hs)
  intro ab
  change (L (C ab.1 + D ab.2), R (C ab.1 + D ab.2)) = ab
  apply Prod.ext
  · change L (C ab.1 + D ab.2) = ab.1
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, eL, eL', LinearMap.id_apply,
      LinearMap.zero_apply, add_zero]
  · change R (C ab.1 + D ab.2) = ab.2
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, eR', eR, LinearMap.id_apply,
      LinearMap.zero_apply, zero_add]

set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Kähler class on the product restricts to Kähler classes on both factors. -/
theorem productDeRhamTwoFiberRestrictions_mem_kahler (p : M) (q : N)
    {a : AtlasDeRhamTwo P (A P)} (ha : a ∈ kahlerChartClasses P (A P)) :
    (productDeRhamTwoFiberRestrictions hc hd hs ht p q a).1 ∈ kahlerChartClasses c (A c) ∧
      (productDeRhamTwoFiberRestrictions hc hd hs ht p q a).2 ∈ kahlerChartClasses d (A d) := by
  let hP := holomorphicProductCharts_transition_analyticAt c d hc hd
  let hp := productChart_selector hs ht
  exact ⟨(holomorphicProductCharts_leftFiber c d hc q).deRhamTwoPullback_mem_kahler hc hP hp
      (holomorphicProductCharts_leftFiber_derivative_injective c d hc q) ha,
    (holomorphicProductCharts_rightFiber c d hd p).deRhamTwoPullback_mem_kahler hd hP hp
      (holomorphicProductCharts_rightFiber_derivative_injective c d hd p) ha⟩

end

end Uniruledness.AbelianCover
