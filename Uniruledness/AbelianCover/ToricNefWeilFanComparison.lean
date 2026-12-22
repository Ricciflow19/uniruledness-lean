import Uniruledness.AbelianCover.ToricRayMonomialCutCycle
import Uniruledness.AbelianCover.ToricNefWeilChowIntersection
import Uniruledness.AbelianCover.ToricBasisDivisorIntersections

/-!
# The intrinsic Cartier action on actual divisor classes agrees with fan multiplication
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

private def wallPairDegree (v : WallIndex) (l : Fin 3) : ℤ :=
  let p := appendixACubicIntersections.pair (boundaryClass (indexedWall v).1) (boundaryClass (indexedWall v).2)
  ![p.x,p.y,p.z] l

private def basisRayDegree (k : Fin 3) (a : Fin 6) (l : Fin 3) : ℤ :=
  let p := appendixACubicIntersections.pair (divisorBasisRay k) (boundaryClass a)
  ![p.x,p.y,p.z] l

set_option maxRecDepth 4096 in
set_option maxHeartbeats 48000000 in
/-- The multiplicity-weighted actual wall pairings of a feasible
vertex monomial on a ray are the required basis-divisor pairings. -/
theorem toricNefBasisRayWallDegreeSum (k : Fin 3) (a : Fin 6) (j : MaximalChart) (l : Fin 3)
    (ha : a ∈ chartFacets j) :
    (∑ v : WallIndex, toricRayMonomialWallCoefficient a
      (toricMonomialDivisor (toricNefBasisDivisor k) (toricNefBasisVertexWeight k j)) v * wallPairDegree v l) =
      basisRayDegree k a l := by
  revert ha
  fin_cases k <;> fin_cases a <;> fin_cases j <;> fin_cases l <;> decide

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance nefComparisonIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance nefComparisonProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance nefComparisonNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The action on a ray Weil class is the actual Cartier action on
its integral prime-divisor surface. -/
theorem toricNefWeilChowIntersection_ray (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z) (a : Fin 6) :
    toricNefWeilChowIntersection K b hb (toricRayWeilClass K a) =
      toricNefSurfaceChowIntersection K (toricPrimeDivisorSurface K (toricRayPrime K a) (toricRayPrime_coheight K a)) b hb :=
  toricWeilCycleNefIntersection_prime K b hb (toricRayPrime K a) (toricRayPrime_coheight K a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine monomial section computes the nef basis intersection
on each invariant prime divisor, giving the fan product. -/
theorem toricNefWeilChowIntersection_basis_ray_fan (k : Fin 3) (a : Fin 6) :
    (toricGeometricFanCurveEquiv K
      (toricNefWeilChowIntersection K (toricNefBasisAlgebraicLine K k)
        (toricNefBasisAlgebraicLine_nonnegative K k) (toricRayWeilClass K a))).val =
      chowGenerator k * chowClass (boundaryClass a) := by
  let S := toricPrimeDivisorSurface K (toricRayPrime K a) (toricRayPrime_coheight K a)
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  have hS : Set.range S.inclusion = rayBoundarySet K a := by
    rw [closedImmersion_range_eq_genericClosure S.inclusion]
    have hη : S.inclusion (genericPoint S.toScheme) = toricRayPrime K a :=
      toricPrimeDivisorSurface_generic K (toricRayPrime K a) (toricRayPrime_coheight K a)
    rw [hη,toricRayPrime_closure]
  let j := (exists_maximalChart_ray a).choose
  have hj : a ∈ chartFacets j := (exists_maximalChart_ray a).choose_spec
  let d := toricNefBasisDivisor k
  let w := toricNefBasisVertexWeight k j
  have hw : ∀ b : Fin 6, 0 ≤ d b + rayPairing b w := toricNefBasisVertexWeight_feasible k j
  have ha : toricMonomialDivisor d w a = 0 := by
    change d a + rayPairing a (-divisorLocalCharacter d j) = 0
    rw [map_neg,divisorLocalCharacter_pairing d j hj,add_neg_cancel]
  obtain ⟨s,hChart⟩ := exists_toricMonomialGlobalSection K d w hw
  have hs := toricRayMonomialSection_ne_zero K S a hS d w hw ha s hChart
  rw [toricNefWeilChowIntersection_ray]
  have hSection := toricNefSurfaceChowIntersection_section K S (toricNefBasisAlgebraicLine K k)
    (toricNefBasisAlgebraicLine_nonnegative K k) s hs
  rw [hSection,toricNefBasisPullbackCartier_eq_explicit]
  change (toricGeometricFanCurveEquiv K (toricCurveChowClass K
    (toricRayMonomialCutCycle K S d s hs))).val = _
  rw [toricRayMonomialCutCycle_eq_wallSum K S a hS d w hw ha s hChart hs]
  let z : fanChowCurves := ⟨chowGenerator k * chowClass (boundaryClass a),by
    rw [← chowClass_basisRay]
    exact chowClass_mul_mem_fanChowCurves _ _⟩
  change _ = z.val
  apply congrArg Subtype.val
  apply fanChowCurveDegreeEquiv.injective
  let F : ToricCurveChowGroup K →+ (Fin 3 → ℤ) :=
    fanCurveDegreeVector.comp ((fanChowCurves.subtype).comp (toricGeometricFanCurveEquiv K).toAddMonoidHom)
  change F (toricCurveChowClass K (∑ v : WallIndex,
    toricRayMonomialWallCoefficient a (toricMonomialDivisor d w) v •
      toricIntegralCurveCycle K (toricIntegralWallCurve K v))) = fanCurveDegreeVector z.val
  rw [map_sum,map_sum]
  funext l
  have hWall (v : WallIndex) : F (toricWallChowClass K v) l = wallPairDegree v l := by
    change fanCurveDegreeVector (toricGeometricFanCurveEquiv K (toricWallChowClass K v)).val l = _
    rw [toricGeometricFanCurveEquiv_wall,fanCurveDegreeVector_chowClass_mul]
    rfl
  simp only [map_zsmul,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul]
  change (∑ v : WallIndex, toricRayMonomialWallCoefficient a (toricMonomialDivisor d w) v *
    F (toricWallChowClass K v) l) = fanCurveDegreeVector (chowGenerator k * chowClass (boundaryClass a)) l
  simp_rw [hWall]
  rw [← chowClass_basisRay,fanCurveDegreeVector_chowClass_mul]
  exact toricNefBasisRayWallDegreeSum k a j l hj

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For every actual Weil divisor class, the intrinsic Cartier action
of each nef basis line agrees with multiplication by its fan class. -/
theorem toricNefWeilChowIntersection_basis_fan (k : Fin 3)
    (z : WeilDivisorClassGroup (X := toricScheme K)) :
    (toricGeometricFanCurveEquiv K
      (toricNefWeilChowIntersection K (toricNefBasisAlgebraicLine K k)
        (toricNefBasisAlgebraicLine_nonnegative K k) z)).val =
      chowGenerator k * (toricWeilFanChowEquiv K z).val := by
  obtain ⟨d,rfl⟩ := invariantWeilClass_surjective K z
  rw [invariantWeilClass_eq_sum]
  simp only [map_sum,map_zsmul]
  change (fanChowCurves.subtype (∑ a : Fin 6, d a • toricGeometricFanCurveEquiv K
    (toricNefWeilChowIntersection K (toricNefBasisAlgebraicLine K k)
      (toricNefBasisAlgebraicLine_nonnegative K k) (toricRayWeilClass K a)))) =
      chowGenerator k * (fanChowDivisors.subtype (∑ a : Fin 6, d a • toricWeilFanChowEquiv K (toricRayWeilClass K a)))
  simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply,toricNefWeilChowIntersection_basis_ray_fan,
    toricWeilFanChowEquiv_ray,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [zsmul_eq_mul]
  ring

/-- The actual Cartier action is the geometric divisor product for
all classes whenever one factor is a nef basis class. -/
theorem toricNefWeilChowIntersection_basis_product (k : Fin 3)
    (z : WeilDivisorClassGroup (X := toricScheme K)) :
    toricNefWeilChowIntersection K (toricNefBasisAlgebraicLine K k)
      (toricNefBasisAlgebraicLine_nonnegative K k) z =
      toricGeometricDivisorProduct K (toricGeometricDivisorBasis K k) z := by
  apply (toricGeometricFanCurveEquiv K).injective
  apply Subtype.ext
  rw [toricNefWeilChowIntersection_basis_fan,toricGeometricDivisorProduct_fan,toricGeometricDivisorBasis_fan]

end

end Uniruledness.AbelianCover
