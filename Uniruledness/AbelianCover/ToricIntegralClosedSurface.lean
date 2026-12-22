import Uniruledness.AbelianCover.ReducedPointClosure
import Uniruledness.AbelianCover.ToricZeroChowDegree

/-!
# Actual integral closed surfaces in the toric threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- A genuine integral closed surface, defined by its function-field
transcendence degree over the ground field. -/
structure ToricIntegralClosedSurface where
  toScheme : Scheme.{u}
  integral : IsIntegral toScheme
  noetherian : IsNoetherian toScheme
  inclusion : toScheme ⟶ toricScheme K
  closedImmersion : IsClosedImmersion inclusion
  trdeg_eq_two :
    letI := integral
    letI : Algebra K toScheme.functionField :=
      (genericPointGroundMap K (inclusion ≫ toricStructureMap K)).toAlgebra
    Algebra.trdeg K toScheme.functionField = (2 : Cardinal.{u})

/-- Every actual integral closed surface of the toric threefold is
proper over the ground field. -/
theorem ToricIntegralClosedSurface.proper (S : ToricIntegralClosedSurface K) :
    IsProper (S.inclusion ≫ toricStructureMap K) := by
  letI := S.closedImmersion
  letI := toricStructureMap_proper K
  infer_instance

/-- A surface point has codimension at most two. -/
theorem ToricIntegralClosedSurface.coheight_le_two (S : ToricIntegralClosedSurface K)
    (x : S.toScheme) : coheight x ≤ 2 := by
  letI := S.integral
  letI := S.proper K
  exact (integralFiniteTypeScheme_point_coheight_bounds K
    (S.inclusion ≫ toricStructureMap K) 2 S.trdeg_eq_two x).1

/-- Every closed point of an actual surface has codimension two. -/
theorem ToricIntegralClosedSurface.closedPoint_coheight_two (S : ToricIntegralClosedSurface K)
    (x : S.toScheme) (hx : IsClosed ({x} : Set S.toScheme)) : coheight x = 2 := by
  letI := S.integral
  letI := S.proper K
  exact (integralFiniteTypeScheme_point_coheight_bounds K
    (S.inclusion ≫ toricStructureMap K) 2 S.trdeg_eq_two x).2 hx

/-- A codimension-one point of a surface is not closed. -/
theorem ToricIntegralClosedSurface.codimOne_not_closed (S : ToricIntegralClosedSurface K)
    (x : S.toScheme) (hx : coheight x = 1) : ¬IsClosed ({x} : Set S.toScheme) := by
  intro h
  have he := S.closedPoint_coheight_two K x h
  rw [hx] at he
  norm_num at he

/-- A codimension-one point of a surface is nongeneric. -/
theorem ToricIntegralClosedSurface.codimOne_not_generic (S : ToricIntegralClosedSurface K)
    (x : S.toScheme) (hx : coheight x = 1) :
    letI := S.integral; x ≠ genericPoint S.toScheme := by
  letI := S.integral
  intro h
  have he : coheight (genericPoint S.toScheme) = 0 := coheight_eq_zero.mpr
    (fun y _ => integralScheme_le_genericPoint S.toScheme y)
  rw [← h,hx] at he
  norm_num at he

set_option maxHeartbeats 10000000 in
/-- The reduced closure of a codimension-one surface point is a
genuine integral curve, with its closed immersion into the toric scheme. -/
def ToricIntegralClosedSurface.pointCurve (S : ToricIntegralClosedSurface K)
    (x : S.toScheme) (hx : coheight x = 1) : ToricIntegralClosedCurve K where
  toScheme := reducedPointClosure S.toScheme x
  integral := reducedPointClosure_isIntegral S.toScheme x
  noetherian := by
    letI := S.noetherian
    exact reducedPointClosure_isNoetherian S.toScheme x
  inclusion := reducedPointClosureInclusion S.toScheme x ≫ S.inclusion
  closedImmersion := by
    letI := S.closedImmersion
    infer_instance
  coheight_le_one := by
    letI := S.integral
    exact reducedPointClosure_coheight_le_of_nonGeneric x 1
      (S.coheight_le_two K) (S.codimOne_not_generic K x hx)
  hasNonGenericPoint := reducedPointClosure_exists_nonGeneric S.toScheme x
    (S.codimOne_not_closed K x hx)

/-- The generic image of the actual curve formed by the point
closure is the original surface point considered in the ambient scheme. -/
theorem ToricIntegralClosedSurface.pointCurve_genericImage (S : ToricIntegralClosedSurface K)
    (x : S.toScheme) (hx : coheight x = 1) :
    let C := S.pointCurve K x hx
    letI := C.integral
    C.inclusion (genericPoint C.toScheme) = S.inclusion x := by
  letI := reducedPointClosure_isIntegral S.toScheme x
  change S.inclusion (reducedPointClosureInclusion S.toScheme x
    (genericPoint (reducedPointClosure S.toScheme x))) = S.inclusion x
  rw [reducedPointClosure_genericPoint]

end

end Uniruledness.AbelianCover
