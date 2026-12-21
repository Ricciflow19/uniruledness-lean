import Uniruledness.AbelianCover.ToricPrimeDivisorCodimension
import Uniruledness.AbelianCover.ToricGeometricCurveChowEquiv

/-!
# Pushforward of surface divisor classes to actual curve Chow classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K)

local instance surfaceWeilIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceWeilNoetherian : IsNoetherian S.toScheme := S.noetherian
local instance surfaceWeilClosed : IsClosedImmersion S.inclusion := S.closedImmersion

/-- Pushing a Weil divisor on an actual integral surface produces
an actual algebraic one-cycle. -/
theorem toricSurfaceWeilCycle_mem_curveCycles
    (D : AlgebraicCycle.weilDivisors S.toScheme ℤ) :
    AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) D.val ∈ toricGeometricCurveCycles K := by
  intro y hy
  by_cases h : y ∈ Set.range S.inclusion
  · obtain ⟨x,rfl⟩ := h
    have hCoeff := closedImmersion_cycle_map_apply_image S.inclusion
      (residueDegree_one_closedImmersion S.inclusion) D.val x
    have hx : D.val x ≠ 0 := fun hz => hy (hCoeff.trans hz)
    have hh := D.property
    rw [AlgebraicCycle.mem_weilDivisors] at hh
    have hcodim : coheight x = 1 := hh hx
    exact ⟨S.pointCurve K x hcodim, S.pointCurve_genericImage K x hcodim⟩
  · exact (hy (closedImmersion_cycle_map_apply_outside S.inclusion D.val y h)).elim

/-- The additive pushforward from surface Weil divisors to the
actual one-cycle group. -/
def toricSurfaceWeilCycleMap :
    AlgebraicCycle.weilDivisors S.toScheme ℤ →+ toricGeometricCurveCycles K where
  toFun D := ⟨AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) D.val,
    toricSurfaceWeilCycle_mem_curveCycles K S D⟩
  map_zero' := by
    apply Subtype.ext
    ext y
    by_cases h : y ∈ Set.range S.inclusion
    · obtain ⟨x,rfl⟩ := h
      exact closedImmersion_cycle_map_apply_image S.inclusion
        (residueDegree_one_closedImmersion S.inclusion) 0 x
    · exact closedImmersion_cycle_map_apply_outside S.inclusion 0 y h
  map_add' D E := by
    apply Subtype.ext
    ext y
    by_cases h : y ∈ Set.range S.inclusion
    · obtain ⟨x,rfl⟩ := h
      change AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) (D.val+E.val) (S.inclusion x) =
        AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) D.val (S.inclusion x) +
          AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) E.val (S.inclusion x)
      simp only [closedImmersion_cycle_map_apply_image S.inclusion (residueDegree_one_closedImmersion S.inclusion),
        Function.locallyFinsuppWithin.coe_add,Pi.add_apply]
    · change AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) (D.val+E.val) y =
        AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) D.val y +
          AlgebraicCycle.map S.inclusion (fun _ => ()) (fun _ => ()) E.val y
      simp only [closedImmersion_cycle_map_apply_outside S.inclusion _ y h,add_zero]

/-- The pushforward of Weil-divisor classes on a surface descends to
the actual curve Chow group of the toric threefold. -/
def toricSurfaceWeilChowMap : WeilDivisorClassGroup (X := S.toScheme) →+ ToricCurveChowGroup K :=
  QuotientAddGroup.lift _ ((toricCurveChowClass K).comp (toricSurfaceWeilCycleMap K S)) (by
    rintro D ⟨v,rfl⟩
    exact AddMonoidHom.mem_ker.mpr (toricSurfacePrincipalCycle_chowClass_zero K S (v.toMul : S.toScheme.functionField)))

theorem toricSurfaceWeilChowMap_class (D : AlgebraicCycle.weilDivisors S.toScheme ℤ) :
    toricSurfaceWeilChowMap K S (QuotientAddGroup.mk' (principalWeilDivisor (X := S.toScheme)).range D) =
      toricCurveChowClass K (toricSurfaceWeilCycleMap K S D) := rfl

variable (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

/-- Intersecting an actual integral closed surface with a nef line
gives its intrinsic pulled-back divisor class pushed to the genuine
one-cycle Chow group. -/
def toricNefSurfaceChowIntersection : ToricCurveChowGroup K :=
  toricSurfaceWeilChowMap K S (toricNefCurvePullbackClass K S.inclusion b hb)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intersection on a surface can be computed using any common
section whose pullback is nonzero. -/
theorem toricNefSurfaceChowIntersection_section (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback S.inclusion b.toModule s ≠ 0) :
    toricNefSurfaceChowIntersection K S b hb =
      toricCurveChowClass K (toricSurfaceWeilCycleMap K S
        (toricPulledBackSectionCartier K S.inclusion b s hs).toWeilDivisor) := by
  unfold toricNefSurfaceChowIntersection
  rw [toricNefCurvePullbackClass_eq K S.inclusion b hb _ hs]
  letI (i : ToricNonemptyPullbackChart K S.inclusion) :
      Nonempty (toricNonemptyPullbackOpen K S.inclusion i) := i.property
  have hD := framedGlobalSectionCartier_toWeilDivisor_eq_of_cover
    (toricNonemptyPullbackOpen K S.inclusion) (toricPullbackLineFrame K S.inclusion b hb)
      (toricNonemptyPullbackOpen_cover K S.inclusion)
    (toricNonemptyPullbackOpen K S.inclusion) (toricPulledBackChartFrame K S.inclusion b)
      (toricNonemptyPullbackOpen_cover K S.inclusion)
    (schemeGlobalSectionPullback S.inclusion b.toModule s) hs
  change (toricPullbackSectionCartier K S.inclusion b hb _ hs).toWeilDivisor =
    (toricPulledBackSectionCartier K S.inclusion b s hs).toWeilDivisor at hD
  unfold RationalCartierEquations.toWeilClass
  rw [hD]
  exact toricSurfaceWeilChowMap_class K S _

end

end Uniruledness.AbelianCover
