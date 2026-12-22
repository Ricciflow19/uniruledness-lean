import Uniruledness.AbelianCover.ProductKahlerFiberRestrictions
import Uniruledness.AbelianCover.ProductNormalizedLocalPrimitives
import Uniruledness.AbelianCover.ProductPrimitivePartitionGluing
import Uniruledness.AbelianCover.FiniteConvexChartPartition

/-!
# Degree-two de Rham splitting with a simply connected factor
-/

namespace Uniruledness.AbelianCover

open Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [Fintype J]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  {s : M → I} (hs : ∀ p, p ∈ (c (s p)).source)
  {t : N → J} (ht : ∀ p, p ∈ (d (t p)).source)
  (partition : FiniteConvexChartPartition d)

private abbrev A {X V K : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : K → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x

local notation "P" => holomorphicProductCharts c d

variable [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace N]

set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
include partition in
/-- A degree-two class with zero restrictions on both factor fibers is zero
when the left factor is simply connected. -/
theorem productDeRhamTwo_eq_zero_of_fiberRestrictions_eq_zero (o : M) (q : N)
    (a : AtlasDeRhamTwo P (A P))
    (hLeft : (productDeRhamTwoFiberRestrictions hc hd hs ht o q a).1 = 0)
    (hRight : (productDeRhamTwoFiberRestrictions hc hd hs ht o q a).2 = 0) : a = 0 := by
  obtain ⟨η, hη, hLocal⟩ := exists_productNormalizedLocalPrimitives_of_zeroFiberRestrictions
    hc hd s hs t ht o q a partition.center partition.center_mem partition.convex
    hLeft hRight
  classical
  let α (j : J) := Classical.choice (hLocal j)
  have hExact : η ∈ exactChartTwoForms P (A P) := productClosedTwoForm_exact_of_normalizedPrimitives s hs hc hd η o α
    partition.weight partition.support_subset partition.sum_one partition.smooth
  rw [← hη]
  change (Submodule.Quotient.mk η : AtlasDeRhamTwo P (A P)) = Submodule.Quotient.mk 0
  apply (atlasDeRhamTwo_classes_eq_iff P (A P) η 0).mpr
  obtain ⟨θ, hθ⟩ := hExact
  refine ⟨θ, fun i x hx => ?_⟩
  change η.val i x - 0 = _
  rw [sub_zero]
  exact hθ i x hx

set_option backward.isDefEq.respectTransparency false in
include partition in
/-- The two factor restrictions recover every degree-two class on the product. -/
theorem productDeRhamTwoFiberRestrictions_rightInverse (o : M) (q : N) :
    Function.RightInverse (productDeRhamTwoFiberRestrictions hc hd hs ht o q)
      (productDeRhamTwoAssembly hc hd hs ht) := by
  let R := productDeRhamTwoFiberRestrictions hc hd hs ht o q
  let C := productDeRhamTwoAssembly hc hd hs ht
  intro a
  have hC : R (C (R a)) = R a := productDeRhamTwoFiberRestrictions_leftInverse hc hd hs ht o q (R a)
  have hR : R (a - C (R a)) = R a - R a := (map_sub R a _).trans (congrArg (R a - ·) hC)
  have hLeft : (R (a - C (R a))).1 = 0 := (congrArg Prod.fst hR).trans (sub_self _)
  have hRight : (R (a - C (R a))).2 = 0 := (congrArg Prod.snd hR).trans (sub_self _)
  have h := productDeRhamTwo_eq_zero_of_fiberRestrictions_eq_zero hc hd hs ht partition o q
    (a - C (R a)) hLeft hRight
  exact (sub_eq_zero.mp h).symm

set_option backward.isDefEq.respectTransparency false in
include partition in
/-- Every product Kähler class is the sum of pullbacks of its Kähler
restrictions to the two factors. -/
theorem productKahlerClass_eq_assembly (o : M) (q : N)
    (a : AtlasDeRhamTwo P (A P)) (ha : a ∈ kahlerChartClasses P (A P)) :
    ∃ b : AtlasDeRhamTwo c (A c), ∃ e : AtlasDeRhamTwo d (A d),
      b ∈ kahlerChartClasses c (A c) ∧ e ∈ kahlerChartClasses d (A d) ∧
        productDeRhamTwoAssembly hc hd hs ht (b, e) = a := by
  let f := productDeRhamTwoFiberRestrictions hc hd hs ht o q a
  have h := productDeRhamTwoFiberRestrictions_mem_kahler hc hd hs ht o q ha
  refine ⟨f.1, f.2, h.1, h.2, ?_⟩
  exact productDeRhamTwoFiberRestrictions_rightInverse hc hd hs ht partition o q a

end

end Uniruledness.AbelianCover
