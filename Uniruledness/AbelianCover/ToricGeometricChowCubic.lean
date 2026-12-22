import Uniruledness.AbelianCover.ToricChowCodimensionGroups

/-!
# The Appendix A numerical formulas evaluated in the full geometric Chow ring
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance geometricCubicIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance geometricCubicProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance geometricCubicNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The degree of a triple intersection in the actual geometric
Chow groups, using the intrinsic Cartier operations. -/
def toricGeometricTripleDegree (a b c : WeilDivisorClassGroup (X := toricScheme K)) : ℤ :=
  toricZeroChowDegree K (toricDivisorCurveIntersection K c (toricDivisorWeilIntersection K a b))

/-- Taking algebraic degree on the actual zero-cycle group is
compatible with the normalized fan top coordinate. -/
theorem toricGeometricFanTopClass_degree (z : ToricZeroChowGroup K) :
    chowDegree (toricGeometricFanTopClass K z) = toricZeroChowDegree K z := by
  change chowDegree (toricZeroChowDegree K z • chowBasisElement 7) = _
  rw [map_zsmul,chowDegree_top,zsmul_eq_mul,mul_one]
  rfl

/-- The degree of every triple product of actual Cartier classes is
its degree in the fan Chow ring. -/
theorem toricGeometricTripleDegree_fan (a b c : WeilDivisorClassGroup (X := toricScheme K)) :
    toricGeometricTripleDegree K a b c = chowDegree
      ((toricWeilFanChowEquiv K a).val * (toricWeilFanChowEquiv K b).val * (toricWeilFanChowEquiv K c).val) := by
  unfold toricGeometricTripleDegree
  rw [← toricGeometricFanTopClass_degree K,toricDivisorCurveIntersection_fan,toricDivisorWeilIntersection_fan,mul_comm]

/-- The actual triple intersection of arbitrary integral divisor
coordinates is the cubic in Appendix A. -/
theorem toricGeometricTripleDegree_coordinates (p q r : Character) :
    toricGeometricTripleDegree K (geometricWeilClassEquiv K p) (geometricWeilClassEquiv K q)
      (geometricWeilClassEquiv K r) = appendixACubicIntersections.degree ⟨p 0,p 1,p 2⟩ ⟨q 0,q 1,q 2⟩ ⟨r 0,r 1,r 2⟩ := by
  rw [toricGeometricTripleDegree_fan,toricWeilFanChowEquiv_coordinates,toricWeilFanChowEquiv_coordinates,
    toricWeilFanChowEquiv_coordinates,chowDegree_class_triple]

/-- The cubic formula also holds in all six boundary representatives. -/
theorem toricGeometricTripleDegree_invariant (p q r : InvariantDivisor) :
    toricGeometricTripleDegree K (invariantWeilClass K p) (invariantWeilClass K q) (invariantWeilClass K r) =
      appendixACubicIntersections.degree (classCoordinates p) (classCoordinates q) (classCoordinates r) := by
  rw [toricGeometricTripleDegree_fan,toricWeilFanChowEquiv_invariant,toricWeilFanChowEquiv_invariant,
    toricWeilFanChowEquiv_invariant,chowDegree_class_triple]

/-- The degree-one normalization is evaluated on actual geometric
classes of the three boundary divisors. -/
theorem toricGeometricTripleDegree_normalization :
    toricGeometricTripleDegree K (toricRayWeilClass K 2) (toricRayWeilClass K 3) (toricRayWeilClass K 5) = 1 := by
  rw [toricGeometricTripleDegree_fan,toricWeilFanChowEquiv_ray,toricWeilFanChowEquiv_ray,
    toricWeilFanChowEquiv_ray,chowBoundary_normalization,chowDegree_top]

/-- Equation (43) in the genuine geometric Chow ring. -/
theorem toricGeometricTripleDegree_hSquared_boundaries :
    (List.finRange 6).map (fun a => toricGeometricTripleDegree K (toricRayWeilClass K 5)
      (toricRayWeilClass K 5) (toricRayWeilClass K a)) = [0,1,2,1,1,3] := by
  simp only [toricGeometricTripleDegree_fan,toricWeilFanChowEquiv_ray]
  exact chowDegree_hSquared_boundaries

/-- Equation (44), with the denominator cleared by using the true
integral divisor class of 3L. -/
theorem toricGeometricTripleDegree_threeLSquare (x y z : ℤ) :
    toricGeometricTripleDegree K (geometricWeilClassEquiv K ![threeL.x,threeL.y,threeL.z])
      (geometricWeilClassEquiv K ![x,y,z]) (geometricWeilClassEquiv K ![x,y,z]) =
      2 * (x*x + x*y + x*z + y*y + 2*y*z) := by
  rw [toricGeometricTripleDegree_coordinates]
  exact threeLSquareDegree _ appendixACubicIntersections_satisfyRelations x y z

/-- The actual intersection of 3L with the square of the first ray
boundary gives six. -/
theorem toricGeometricTripleDegree_threeL_boundaryZeroSquared :
    toricGeometricTripleDegree K (geometricWeilClassEquiv K ![threeL.x,threeL.y,threeL.z])
      (toricRayWeilClass K 0) (toricRayWeilClass K 0) = 6 := by
  rw [toricGeometricTripleDegree_fan,toricWeilFanChowEquiv_coordinates,toricWeilFanChowEquiv_ray]
  exact chowDegree_threeL_boundaryZero_squared

end

end Uniruledness.AbelianCover
