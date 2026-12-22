import Uniruledness.AbelianCover.ToricSurfaceLocalIntersection
import Uniruledness.AbelianCover.RationalFunctionClosedRestriction

/-!
# Actual closed curves corresponding to the codimension-one points
of an integral surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K)

local instance surfaceComponentIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceComponentNoetherian : IsNoetherian S.toScheme := S.noetherian

/-- A point of codimension one in the actual surface. -/
abbrev ToricSurfaceCurvePoint := {y : S.toScheme // coheight y = 1}

variable (y : ToricSurfaceCurvePoint K S)

/-- The reduced closure of the point as an actual closed integral curve. -/
abbrev toricSurfaceComponent := S.pointCurve K y.val y.property

/-- The surface component's actual underlying scheme. -/
abbrev toricSurfaceComponentScheme := (toricSurfaceComponent K S y).toScheme

instance toricSurfaceComponent_integral : IsIntegral (toricSurfaceComponentScheme K S y) :=
  (toricSurfaceComponent K S y).integral

instance toricSurfaceComponent_noetherian : IsNoetherian (toricSurfaceComponentScheme K S y) :=
  (toricSurfaceComponent K S y).noetherian

/-- Its inclusion in the surface. -/
def toricSurfaceComponentInclusion : toricSurfaceComponentScheme K S y ⟶ S.toScheme :=
  reducedPointClosureInclusion S.toScheme y.val

instance toricSurfaceComponentInclusion_closed :
    IsClosedImmersion (toricSurfaceComponentInclusion K S y) :=
  inferInstanceAs (IsClosedImmersion (reducedPointClosureInclusion S.toScheme y.val))

/-- The inclusion in the ambient toric scheme is the composition. -/
theorem toricSurfaceComponentInclusion_comp :
    toricSurfaceComponentInclusion K S y ≫ S.inclusion = (toricSurfaceComponent K S y).inclusion := rfl

theorem toricSurfaceComponentInclusion_generic :
    toricSurfaceComponentInclusion K S y (genericPoint (toricSurfaceComponentScheme K S y)) = y.val :=
  reducedPointClosure_genericPoint S.toScheme y.val

theorem toricSurfaceComponentInclusion_range :
    Set.range (toricSurfaceComponentInclusion K S y) = closure ({y.val} : Set S.toScheme) :=
  reducedPointClosure_range S.toScheme y.val

theorem toricSurfaceComponent_coheight_le_one (z : toricSurfaceComponentScheme K S y) :
    coheight z ≤ 1 := (toricSurfaceComponent K S y).coheight_le_one z

/-- Every closed point of a surface component has codimension one
inside the component. -/
theorem toricSurfaceComponent_closed_coheight_one (z : toricSurfaceComponentScheme K S y)
    (hz : IsClosed ({z} : Set (toricSurfaceComponentScheme K S y))) : coheight z = 1 := by
  let C := toricSurfaceComponent K S y
  letI := C.closedImmersion
  letI := toricStructureMap_proper K
  letI : IsProper (C.inclusion ≫ toricStructureMap K) := inferInstance
  exact (integralFiniteTypeScheme_point_coheight_bounds K (C.inclusion ≫ toricStructureMap K)
    1 (C.trdeg_eq_one K) z).2 hz

/-- The local prime corresponding to a surface component through a
given point is its actual stalk-map kernel. -/
theorem toricSurfaceComponent_localPrime_generic
    (z : toricSurfaceComponentScheme K S y) :
    S.toScheme.fromSpecStalk (toricSurfaceComponentInclusion K S y z)
      (closedImmersionStalkPrime (toricSurfaceComponentInclusion K S y) z) = y.val := by
  rw [closedImmersionStalkPrime_genericImage,toricSurfaceComponentInclusion_generic]

theorem toricSurfaceComponent_localPrime_height
    (z : toricSurfaceComponentScheme K S y) :
    (closedImmersionStalkPrime (toricSurfaceComponentInclusion K S y) z).asIdeal.height = 1 := by
  rw [schemeLocalSpectrum_height,toricSurfaceComponent_localPrime_generic]
  exact y.property

/-- A point of the surface lies on the component precisely when the
component's generic point specializes to it. -/
theorem toricSurfaceComponent_mem_range_iff (x : S.toScheme) :
    x ∈ Set.range (toricSurfaceComponentInclusion K S y) ↔ y.val ⤳ x := by
  rw [toricSurfaceComponentInclusion_range,specializes_iff_mem_closure]

end

end Uniruledness.AbelianCover
