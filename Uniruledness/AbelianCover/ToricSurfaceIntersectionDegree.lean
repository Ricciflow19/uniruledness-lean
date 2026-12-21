import Uniruledness.AbelianCover.ToricSurfaceGlobalIntersection

/-!
# Degrees of the global intersection zero-cycles
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
    (g : X ⟶ Y) [IsClosedImmersion g]
    (f : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion preserves the algebraic degree of a genuine
zero-cycle over an algebraically closed ground field. -/
theorem closedImmersion_zeroCycle_degree
    (D : AlgebraicCycle X ℤ) (hD : D ∈ geometricZeroCycles X) :
    AlgebraicCycle.degree f (AlgebraicCycle.map g (fun _ => ()) (fun _ => ()) D) =
      AlgebraicCycle.degree (g ≫ f) D := by
  have hPoint (y : Y) :
      AlgebraicCycle.map g (fun _ => ()) (fun _ => ()) D y =
        ∑ᶠ x : g ⁻¹' {y}, D x.val := by
    change (∑ᶠ x ∈ g ⁻¹' {y}, D x * (AlgebraicCycle.mapCoeff g (fun _ => ()) (fun _ => ()) x : ℤ)) = _
    simp only [AlgebraicCycle.mapCoeff,if_true,residueDegree_one_closedImmersion,Nat.cast_one,mul_one]
    exact (finsum_set_coe_eq_finsum_mem (g ⁻¹' {y})).symm
  rw [geometricZeroCycle_degree_eq_finsum K f _
    (closedImmersion_cycle_map_mem_geometricZeroCycles g (residueDegree_one_closedImmersion g) D hD),
    geometricZeroCycle_degree_eq_finsum K (g ≫ f) D hD]
  simp_rw [hPoint]
  exact finsum_over_fibers_of_finite_support g D D.finite_support

variable [CharZero K] (S : ToricIntegralClosedSurface K)

local instance surfaceDegreeIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceDegreeNoetherian : IsNoetherian S.toScheme := S.noetherian
local instance surfaceDegreeProper : IsProper (S.inclusion ≫ toricStructureMap K) := S.proper K

variable (v : S.toScheme.functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0)
    (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))

private abbrev surfaceStructure := S.inclusion ≫ toricStructureMap K

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reversed intersection has degree zero because its component
cycles are genuine principal divisors on proper integral curves. -/
theorem toricSurfaceSectionPrincipalIntersection_degree_zero :
    AlgebraicCycle.degree (surfaceStructure K S)
      (toricSurfaceSectionPrincipalIntersection K S v b s hs hAvoid) = 0 := by
  unfold toricSurfaceSectionPrincipalIntersection
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro y hy
  let p := toricSurfaceSectionPoint K S b s hs y
  let C := toricSurfaceComponentScheme K S p
  let c := toricSurfaceComponentInclusion K S p
  let w := toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y
  letI : IsProper (c ≫ surfaceStructure K S) := inferInstance
  have hD := principalCycle_mem_geometricZeroCycles C (toricSurfaceComponent_coheight_le_one K S p) w
  have hZero := properIntegralCurve_principal_degree_zero K (c ≫ surfaceStructure K S)
    (toricSurfaceComponent_coheight_le_one K S p) w
  rw [map_zsmul,closedImmersion_zeroCycle_degree K c (surfaceStructure K S) _ hD]
  change _ • AlgebraicCycle.degree (c ≫ surfaceStructure K S) (rationalFunctionCycle w) = 0
  rw [hZero,zsmul_zero]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
include hs in

/-- Consequently the intersection of the original principal divisor
with the common section has degree zero. -/
theorem toricSurfacePrincipalSectionIntersection_degree_zero (hv : v ≠ 0) :
    AlgebraicCycle.degree (surfaceStructure K S)
      (toricSurfacePrincipalSectionIntersection K S v b s hAvoid) = 0 := by
  rw [toricSurfaceIntersection_reciprocity K S v b s hs hAvoid hv]
  exact toricSurfaceSectionPrincipalIntersection_degree_zero K S v b s hs hAvoid

end

end Uniruledness.AbelianCover
