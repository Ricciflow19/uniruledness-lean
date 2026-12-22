import Uniruledness.AbelianCover.FanChowHigherDegreeVanishing

/-!
# Geometric Chow multiplication and its integral ring comparison with the fan presentation
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance geometricRingIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance geometricRingProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance geometricRingNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- Multiplication on the graded group, given by the fundamental
class, the intrinsic divisor-divisor and divisor-curve actions, and
the dimension bound of the actual threefold. -/
def toricGradedChowMul (x y : ToricGradedChowGroup K) : ToricGradedChowGroup K :=
  (x.1 * y.1,
    x.1 • y.2.1 + y.1 • x.2.1,
    x.1 • y.2.2.1 + y.1 • x.2.2.1 + toricDivisorWeilIntersection K x.2.1 y.2.1,
    x.1 • y.2.2.2 + y.1 • x.2.2.2 + toricDivisorCurveIntersection K x.2.1 y.2.2.1 +
      toricDivisorCurveIntersection K y.2.1 x.2.2.1)

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric multiplication on all actual Chow classes is
carried to fan multiplication by the graded additive comparison. -/
theorem toricGeometricChowAddEquiv_mul (x y : ToricGradedChowGroup K) :
    toricGeometricChowAddEquiv K (toricGradedChowMul K x y) =
      toricGeometricChowAddEquiv K x * toricGeometricChowAddEquiv K y := by
  obtain ⟨n,a,c,z⟩ := x
  obtain ⟨m,b,d,t⟩ := y
  rw [toricGeometricChowAddEquiv_apply,toricGeometricChowAddEquiv_apply K (n,a,c,z),
    toricGeometricChowAddEquiv_apply K (m,b,d,t)]
  dsimp only [toricGradedChowMul]
  let A := (toricWeilFanChowEquiv K a).val
  let B := (toricWeilFanChowEquiv K b).val
  let C := (toricGeometricFanCurveEquiv K c).val
  let D := (toricGeometricFanCurveEquiv K d).val
  let Z := toricGeometricFanTopClass K z
  let T := toricGeometricFanTopClass K t
  have hAT : A * T = 0 := toricGeometricFanDivisor_mul_top_zero K a t
  have hZB : Z * B = 0 := (mul_comm Z B).trans (toricGeometricFanDivisor_mul_top_zero K b z)
  have hCD : C * D = 0 := fanChowCurves_mul_zero _ _
  have hCT : C * T = 0 := toricGeometricFanCurve_mul_top_zero K c t
  have hZD : Z * D = 0 := (mul_comm Z D).trans (toricGeometricFanCurve_mul_top_zero K d z)
  have hZT : Z * T = 0 := toricGeometricFanTop_mul_top_zero K z t
  simp only [map_add,map_zsmul]
  change (n * m) • (1 : FanChowRing) + (n • B + m • A) +
    (n • D + m • C + (toricGeometricFanCurveEquiv K (toricDivisorWeilIntersection K a b)).val) +
      (n • T + m • Z + toricGeometricFanTopClass K (toricDivisorCurveIntersection K a d) +
        toricGeometricFanTopClass K (toricDivisorCurveIntersection K b c)) =
      (n • (1 : FanChowRing) + A + C + Z) * (m • (1 : FanChowRing) + B + D + T)
  rw [toricDivisorWeilIntersection_fan,toricDivisorCurveIntersection_fan,toricDivisorCurveIntersection_fan]
  change (n * m) • (1 : FanChowRing) + (n • B + m • A) + (n • D + m • C + A * B) +
    (n • T + m • Z + A * D + B * C) = _
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    hAT,hZB,hCD,hCT,hZD,hZT,add_zero,zero_add]
  simp only [zsmul_eq_mul,Int.cast_mul]
  ring

/-- The geometric Chow ring of the actual toric threefold, whose
underlying elements are tuples of geometric Chow classes. -/
def ToricGeometricChowRing := ToricGradedChowGroup K

private def toricGeometricChowEquiv : ToricGeometricChowRing K ≃ FanChowRing :=
  (toricGeometricChowAddEquiv K).toEquiv

/-- The ring structure is certified by the additive comparison and
the equality of geometric and fan multiplication. -/
instance toricGeometricChowRingInst : CommRing (ToricGeometricChowRing K) :=
  (toricGeometricChowEquiv K).commRing

/-- Integral ring isomorphism between the genuine graded geometric
Chow ring and the explicit fan quotient of Appendix A. -/
def toricGeometricChowRingComparison : ToricGeometricChowRing K ≃+* FanChowRing where
  toEquiv := toricGeometricChowEquiv K
  map_mul' x y := (toricGeometricChowEquiv K).apply_symm_apply _
  map_add' x y := (toricGeometricChowEquiv K).apply_symm_apply _

/-- The certified ring multiplication is precisely the intrinsic
geometric multiplication on the four graded groups. -/
theorem toricGeometricChowRing_mul (x y : ToricGeometricChowRing K) :
    (x * y : ToricGeometricChowRing K) = toricGradedChowMul K x y := by
  apply (toricGeometricChowRingComparison K).injective
  rw [map_mul]
  exact (toricGeometricChowAddEquiv_mul K x y).symm

/-- Addition on the underlying geometric graded group is the
ordinary componentwise sum. -/
theorem toricGeometricChowRing_add (x y : ToricGeometricChowRing K) :
    (x + y : ToricGeometricChowRing K) = (show ToricGradedChowGroup K from x) + (show ToricGradedChowGroup K from y) := by
  apply (toricGeometricChowRingComparison K).injective
  rw [map_add]
  exact ((toricGeometricChowAddEquiv K).map_add x y).symm

/-- The unit is represented by the fundamental class of the integral
threefold. -/
theorem toricGeometricChowRing_one : (1 : ToricGeometricChowRing K) = (1,0,0,0) := by
  apply (toricGeometricChowRingComparison K).injective
  rw [map_one]
  change 1 = toricGeometricChowAddEquiv K (1,0,0,0)
  rw [toricGeometricChowAddEquiv_apply]
  simp

end

end Uniruledness.AbelianCover
