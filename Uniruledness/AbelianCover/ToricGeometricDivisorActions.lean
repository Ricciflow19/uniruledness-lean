import Uniruledness.AbelianCover.ToricNefWeilFanComparison
import Uniruledness.AbelianCover.ToricNefCurveChowIntersection

/-!
# Cartier actions for arbitrary actual divisor classes, extended integrally from the nef basis
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance geometricActionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance geometricActionProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance geometricActionNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The coordinates in the actual Weil class group give the fan
class through the three divisor generators. -/
theorem toricWeilFanChowEquiv_coordinates (p : Character) :
    (toricWeilFanChowEquiv K (geometricWeilClassEquiv K p)).val = chowClass ⟨p 0,p 1,p 2⟩ := by
  change (toricWeilFanChowEquiv K (weilClassOfCoordinates K p)).val = _
  rw [weilClassOfCoordinates_eq_lift,toricWeilFanChowEquiv_invariant,classCoordinates_lift]

theorem toricWeilFanChowEquiv_basis_sum (z : WeilDivisorClassGroup (X := toricScheme K)) :
    (toricWeilFanChowEquiv K z).val =
      ∑ k : Fin 3, (geometricWeilClassEquiv K).symm z k • chowGenerator k := by
  obtain ⟨p,rfl⟩ := (geometricWeilClassEquiv K).surjective z
  rw [toricWeilFanChowEquiv_coordinates,AddEquiv.symm_apply_apply,Fin.sum_univ_three]
  simp [chowClass,zsmul_eq_mul]

/-- The integral linear combination of intrinsic Cartier actions
associated with the three coordinates of an actual divisor class. -/
def toricDivisorWeilIntersection (a b : WeilDivisorClassGroup (X := toricScheme K)) : ToricCurveChowGroup K :=
  ∑ k : Fin 3, (geometricWeilClassEquiv K).symm a k •
    toricNefWeilChowIntersection K (toricNefBasisAlgebraicLine K k)
      (toricNefBasisAlgebraicLine_nonnegative K k) b

/-- Integral Cartier action of an actual divisor class on the full
geometric curve Chow group. -/
def toricDivisorCurveIntersection (a : WeilDivisorClassGroup (X := toricScheme K))
    (b : ToricCurveChowGroup K) : ToricZeroChowGroup K :=
  ∑ k : Fin 3, (geometricWeilClassEquiv K).symm a k •
    toricNefCurveChowIntersection K (toricNefBasisAlgebraicLine K k)
      (toricNefBasisAlgebraicLine_nonnegative K k) b

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All actual divisor products agree with fan multiplication. -/
theorem toricDivisorWeilIntersection_fan (a b : WeilDivisorClassGroup (X := toricScheme K)) :
    (toricGeometricFanCurveEquiv K (toricDivisorWeilIntersection K a b)).val =
      (toricWeilFanChowEquiv K a).val * (toricWeilFanChowEquiv K b).val := by
  rw [toricWeilFanChowEquiv_basis_sum,Finset.sum_mul]
  unfold toricDivisorWeilIntersection
  simp only [map_sum,map_zsmul]
  change (fanChowCurves.subtype (∑ k : Fin 3, (geometricWeilClassEquiv K).symm a k •
    toricGeometricFanCurveEquiv K (toricNefWeilChowIntersection K (toricNefBasisAlgebraicLine K k)
      (toricNefBasisAlgebraicLine_nonnegative K k) b))) = _
  simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply,toricNefWeilChowIntersection_basis_fan]
  apply Finset.sum_congr rfl
  intro k _
  simp only [zsmul_eq_mul]
  ring

/-- The intrinsic Cartier product of arbitrary divisor classes
coincides with the extension of proper boundary intersections. -/
theorem toricDivisorWeilIntersection_eq_geometricProduct (a b : WeilDivisorClassGroup (X := toricScheme K)) :
    toricDivisorWeilIntersection K a b = toricGeometricDivisorProduct K a b := by
  apply (toricGeometricFanCurveEquiv K).injective
  apply Subtype.ext
  rw [toricDivisorWeilIntersection_fan,toricGeometricDivisorProduct_fan]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual divisor-curve action for every Weil and curve class
is the fan product into the normalized degree-three class. -/
theorem toricDivisorCurveIntersection_fan (a : WeilDivisorClassGroup (X := toricScheme K))
    (b : ToricCurveChowGroup K) :
    toricGeometricFanTopClass K (toricDivisorCurveIntersection K a b) =
      (toricWeilFanChowEquiv K a).val * (toricGeometricFanCurveEquiv K b).val := by
  rw [toricWeilFanChowEquiv_basis_sum,Finset.sum_mul]
  unfold toricDivisorCurveIntersection
  simp only [map_sum,map_zsmul,toricNefCurveChowIntersection_fan]
  apply Finset.sum_congr rfl
  intro k _
  simp only [zsmul_eq_mul]
  ring

end

end Uniruledness.AbelianCover
