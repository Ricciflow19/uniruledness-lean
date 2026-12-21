import Uniruledness.AbelianCover.ToricSurfaceIntersectionLocalSums

/-!
# Global reciprocity for the genuine intersection zero-cycles
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (g : Y ⟶ toricScheme K) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))

/-- A section divisor on an integral curve is a genuine zero-cycle. -/
theorem toricPulledBackSectionCartier_mem_zeroCycles
    (hs : schemeGlobalSectionPullback g b.toModule s ≠ 0) (hDim : ∀ y : Y, coheight y ≤ 1) :
    (toricPulledBackSectionCartier K g b s hs).toCycle ∈ geometricZeroCycles Y := by
  intro x hx
  apply integralCurve_nonGeneric_isClosed Y hDim x
  intro h
  have hη : coheight (genericPoint Y) = 0 :=
    coheight_eq_zero.mpr (fun y _ => integralScheme_le_genericPoint Y y)
  have hOne : coheight x ≠ 1 := by
    rw [h,hη]
    norm_num
  exact hx ((toricSectionLocalEquation_cycle K g b s hs x).trans
    (Scheme.ord_eq_zero_of_coheight_neq_one hOne _))

variable [CharZero K] [IsAlgClosed K] (S : ToricIntegralClosedSurface K)

local instance surfaceGlobalIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceGlobalNoetherian : IsNoetherian S.toScheme := S.noetherian

variable (v : S.toScheme.functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0)
    (hAvoid : ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s (S.inclusion y))

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intersection in the first order is a zero-cycle. -/
theorem toricSurfacePrincipalSectionIntersection_mem_zeroCycles :
    toricSurfacePrincipalSectionIntersection K S v b s hAvoid ∈ geometricZeroCycles S.toScheme := by
  unfold toricSurfacePrincipalSectionIntersection
  apply (geometricZeroCycles S.toScheme).sum_mem
  intro y hy
  apply (geometricZeroCycles S.toScheme).zsmul_mem
  let p := toricSurfacePrincipalPoint K S v y
  let c := toricSurfaceComponentInclusion K S p
  exact closedImmersion_cycle_map_mem_geometricZeroCycles c (residueDegree_one_closedImmersion c) _
    (toricPulledBackSectionCartier_mem_zeroCycles K (c ≫ S.inclusion) b s
      (toricSurfacePrincipalComponent_section_ne_zero K S v b s hAvoid y)
      (toricSurfaceComponent_coheight_le_one K S p))

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reversed intersection is a zero-cycle as well. -/
theorem toricSurfaceSectionPrincipalIntersection_mem_zeroCycles :
    toricSurfaceSectionPrincipalIntersection K S v b s hs hAvoid ∈ geometricZeroCycles S.toScheme := by
  unfold toricSurfaceSectionPrincipalIntersection
  apply (geometricZeroCycles S.toScheme).sum_mem
  intro y hy
  apply (geometricZeroCycles S.toScheme).zsmul_mem
  let p := toricSurfaceSectionPoint K S b s hs y
  let c := toricSurfaceComponentInclusion K S p
  exact closedImmersion_cycle_map_mem_geometricZeroCycles c (residueDegree_one_closedImmersion c) _
    (principalCycle_mem_geometricZeroCycles _ (toricSurfaceComponent_coheight_le_one K S p)
      (toricSurfaceSectionComponent_rationalFunction K S v b s hs hAvoid y))

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two actual intersection zero-cycles agree at every point.
This is global reciprocity of a common section and a rational
function meeting properly on an integral surface, including a
singular surface. -/
theorem toricSurfaceIntersection_reciprocity (hv : v ≠ 0) :
    toricSurfacePrincipalSectionIntersection K S v b s hAvoid =
      toricSurfaceSectionPrincipalIntersection K S v b s hs hAvoid := by
  apply Function.locallyFinsuppWithin.ext
  intro x
  by_cases hx : IsClosed ({x} : Set S.toScheme)
  · obtain ⟨f,g,hf,hg,hRatio,hProper,hSum⟩ :=
      exists_toricSurfaceSection_localIntersection K S b s hs v hv hAvoid x
    rw [toricSurfacePrincipalSectionIntersection_apply_localSum K S v b s hAvoid x hx f g hf hg hRatio,
      toricSurfaceSectionPrincipalIntersection_apply_localSum K S v b s hs hAvoid x hx f g hf hg hRatio hProper]
    exact hSum
  · have hL : toricSurfacePrincipalSectionIntersection K S v b s hAvoid x = 0 := by
      by_contra h
      exact hx ((toricSurfacePrincipalSectionIntersection_mem_zeroCycles K S v b s hAvoid) x h)
    have hR : toricSurfaceSectionPrincipalIntersection K S v b s hs hAvoid x = 0 := by
      by_contra h
      exact hx ((toricSurfaceSectionPrincipalIntersection_mem_zeroCycles K S v b s hs hAvoid) x h)
    exact hL.trans hR.symm

end

end Uniruledness.AbelianCover
