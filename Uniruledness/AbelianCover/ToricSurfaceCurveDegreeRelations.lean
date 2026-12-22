import Uniruledness.AbelianCover.ToricSurfaceIntersectionDegree

/-!
# The vanishing of degrees against every genuine surface principal cycle
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The intrinsic degree of the nef toric line on an actual closed
integral curve. -/
def toricClosedCurveNefDegree (C : ToricIntegralClosedCurve K) (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z) : ℤ := by
  letI := C.integral
  letI := C.noetherian
  letI := C.proper K
  exact toricNefCurvePullbackDegree K C.inclusion (C.inclusion ≫ toricStructureMap K)
    C.coheight_le_one b hb

variable (S : ToricIntegralClosedSurface K)

local instance curveDegreeSurfaceIntegral : IsIntegral S.toScheme := S.integral
local instance curveDegreeSurfaceNoetherian : IsNoetherian S.toScheme := S.noetherian
local instance curveDegreeSurfaceProper : IsProper (S.inclusion ≫ toricStructureMap K) := S.proper K

variable (v : S.toScheme.functionField) (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For every actual integral closed surface and rational function,
the sum of orders times intrinsic nef degrees of the principal
divisor's actual components vanishes. -/
theorem toricSurfacePrincipalCurveDegrees_sum_zero :
    ∑ y : ToricSurfacePrincipalSupport K S v,
      Scheme.ord v y.val *
        toricClosedCurveNefDegree K (toricSurfaceComponent K S (toricSurfacePrincipalPoint K S v y)) b hb = 0 := by
  classical
  by_cases hv : v = 0
  · apply Finset.sum_eq_zero
    intro y hy
    have hZero : Scheme.ord v y.val = 0 :=
      (congrArg (fun w : S.toScheme.functionField => Scheme.ord w y.val) hv).trans (congrFun Scheme.ord_zero y.val)
    rw [hZero,zero_mul]
  obtain ⟨s,hsGen,hAvoid⟩ := exists_toricSurfaceSection_avoiding_nonunits K b S hb v hv
  have hs := toricGlobalSectionPullback_ne_zero_of_nonvanishing K S.inclusion b s
    (genericPoint S.toScheme) hsGen
  have hGlobal := toricSurfacePrincipalSectionIntersection_degree_zero K S v b s hs hAvoid hv
  unfold toricSurfacePrincipalSectionIntersection at hGlobal
  rw [map_sum] at hGlobal
  refine Eq.trans ?_ hGlobal
  apply Finset.sum_congr rfl
  intro y hy
  let p := toricSurfacePrincipalPoint K S v y
  let C := toricSurfaceComponent K S p
  let c := toricSurfaceComponentInclusion K S p
  let f := S.inclusion ≫ toricStructureMap K
  letI : IsProper (c ≫ f) := inferInstance
  letI := C.integral
  letI := C.noetherian
  letI := C.proper K
  have hSection := toricSurfacePrincipalComponent_section_ne_zero K S v b s hAvoid y
  let E := toricSurfacePrincipalComponent_sectionCycle K S v b s hAvoid y
  have hE : E ∈ geometricZeroCycles C.toScheme :=
    toricPulledBackSectionCartier_mem_zeroCycles K (c ≫ S.inclusion) b s hSection C.coheight_le_one
  have hMap := closedImmersion_zeroCycle_degree K c f E hE
  have hDegree := toricNefCurvePullbackDegree_common_section K (c ≫ S.inclusion) b
    (c ≫ f) C.coheight_le_one hb s hSection
  have hIntrinsic : toricClosedCurveNefDegree K C b hb = AlgebraicCycle.degree (c ≫ f) E := by
    unfold toricClosedCurveNefDegree
    change toricNefCurvePullbackDegree K C.inclusion (C.inclusion ≫ toricStructureMap K) _ b hb = _
    exact hDegree
  rw [hIntrinsic,map_zsmul,← hMap,zsmul_eq_mul]
  rfl

end

end Uniruledness.AbelianCover
