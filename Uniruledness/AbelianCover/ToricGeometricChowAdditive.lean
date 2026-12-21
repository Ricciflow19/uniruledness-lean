import Uniruledness.AbelianCover.ToricGeometricDivisorActions

/-!
# The full graded additive geometric Chow group and the fan normal form
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

/-- The homogeneous degree-two monomials in the full fan coordinates. -/
theorem chowCoordinates_curveMonomials (p : Character) :
    chowCoordinates (fanCurveMonomials p) = ![0,0,0,0,p 0,p 1,p 2,0] := by
  change chowCoordinates (p 0 • chowBasisElement 4 + p 1 • chowBasisElement 5 + p 2 • chowBasisElement 6) = _
  simp only [map_add,map_zsmul,chowCoordinates_basisElement]
  funext i
  fin_cases i <;> simp [coordinateVector,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]

/-- The explicit monomial coordinates of the full homogeneous
curve subgroup of the fan ring. -/
def fanCurveMonomialEquiv : Character ≃+ fanChowCurves :=
  AddEquiv.ofBijective fanCurveMonomials.rangeRestrict ⟨by
    intro p q h
    have he := congrArg (fun z : fanChowCurves => chowCoordinates z.val) h
    change chowCoordinates (fanCurveMonomials p) = chowCoordinates (fanCurveMonomials q) at he
    rw [chowCoordinates_curveMonomials,chowCoordinates_curveMonomials] at he
    funext i
    fin_cases i
    · exact congrFun he 4
    · exact congrFun he 5
    · exact congrFun he 6,by
    rintro ⟨z,⟨p,hp⟩⟩
    exact ⟨p,Subtype.ext hp⟩⟩

/-- The degree-one fan class in the full fan coordinates. -/
theorem chowCoordinates_divisorClass (p : Character) :
    chowCoordinates (chowClass ⟨p 0,p 1,p 2⟩) = ![0,p 0,p 1,p 2,0,0,0,0] := by
  have h : chowClass ⟨p 0,p 1,p 2⟩ = p 0 • chowBasisElement 1 + p 1 • chowBasisElement 2 + p 2 • chowBasisElement 3 := by
    simp [chowClass,chowBasisElement,chowMonomial,zsmul_eq_mul]
  rw [h]
  simp only [map_add,map_zsmul,chowCoordinates_basisElement]
  funext i
  fin_cases i <;> simp [coordinateVector,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]

private def gradedCoordinateEquiv : (ℤ × Character × Character × ℤ) ≃+ (Fin 8 → ℤ) where
  toFun p := ![p.1,p.2.1 0,p.2.1 1,p.2.1 2,p.2.2.1 0,p.2.2.1 1,p.2.2.1 2,p.2.2.2]
  invFun p := (p 0,![p 1,p 2,p 3],![p 4,p 5,p 6],p 7)
  left_inv := by
    rintro ⟨n,d,c,t⟩
    change (n,![d 0,d 1,d 2],![c 0,c 1,c 2],t) = (n,d,c,t)
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i
        fin_cases i <;> rfl
      · apply Prod.ext
        · funext i
          fin_cases i <;> rfl
        · rfl
  right_inv := by
    intro p
    funext i
    fin_cases i <;> rfl
  map_add' := by
    intro p q
    funext i
    fin_cases i <;> rfl

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance geometricChowAddIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance geometricChowAddProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance geometricChowAddNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The graded group of geometric Chow classes in codimensions
zero through three. The first component is the coefficient of the
fundamental class of the integral threefold. -/
abbrev ToricGradedChowGroup :=
  ℤ × WeilDivisorClassGroup (X := toricScheme K) × ToricCurveChowGroup K × ToricZeroChowGroup K

/-- Coordinates of actual curve classes in the fan monomial basis. -/
def toricGeometricCurveMonomialEquiv : ToricCurveChowGroup K ≃+ Character :=
  (toricGeometricFanCurveEquiv K).trans fanCurveMonomialEquiv.symm

/-- The additive comparison across all four graded components. -/
def toricGeometricChowAddEquiv : ToricGradedChowGroup K ≃+ FanChowRing :=
  ((AddEquiv.refl ℤ).prodCongr ((geometricWeilClassEquiv K).symm.prodCongr
    ((toricGeometricCurveMonomialEquiv K).prodCongr (toricZeroChowDegreeEquiv K)))).trans
    (gradedCoordinateEquiv.trans chowCoordinates.symm)

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full additive comparison sends each geometric homogeneous
component to its previously identified fan class. -/
theorem toricGeometricChowAddEquiv_apply (x : ToricGradedChowGroup K) :
    toricGeometricChowAddEquiv K x = x.1 • (1 : FanChowRing) +
      (toricWeilFanChowEquiv K x.2.1).val + (toricGeometricFanCurveEquiv K x.2.2.1).val +
      toricGeometricFanTopClass K x.2.2.2 := by
  obtain ⟨n,a,c,z⟩ := x
  let p := (geometricWeilClassEquiv K).symm a
  let q := toricGeometricCurveMonomialEquiv K c
  let t := toricZeroChowDegreeEquiv K z
  have ha : (toricWeilFanChowEquiv K a).val = chowClass ⟨p 0,p 1,p 2⟩ := by
    rw [← toricWeilFanChowEquiv_coordinates K p]
    exact congrArg (fun y => (toricWeilFanChowEquiv K y).val) ((geometricWeilClassEquiv K).apply_symm_apply a).symm
  have hc : (toricGeometricFanCurveEquiv K c).val = fanCurveMonomials q := by
    exact congrArg Subtype.val (fanCurveMonomialEquiv.apply_symm_apply (toricGeometricFanCurveEquiv K c)).symm
  change chowCombination ![n,p 0,p 1,p 2,q 0,q 1,q 2,t] =
    n • (1 : FanChowRing) + (toricWeilFanChowEquiv K a).val + (toricGeometricFanCurveEquiv K c).val +
      toricGeometricFanTopClass K z
  rw [ha,hc]
  apply chowCoordinates.injective
  change chowCoordinates (chowCombination _) = chowCoordinates
    (n • chowBasisElement 0 + chowClass ⟨p 0,p 1,p 2⟩ + fanCurveMonomials q + t • chowBasisElement 7)
  simp only [chowCoordinates_combination,map_add,map_zsmul,chowCoordinates_basisElement,
    chowCoordinates_divisorClass,chowCoordinates_curveMonomials]
  have hn : n • coordinateVector 0 1 = ![n,0,0,0,0,0,0,0] := by
    funext i
    fin_cases i <;> simp [coordinateVector,Pi.smul_apply,zsmul_eq_mul]
  have ht : t • coordinateVector 7 1 = ![0,0,0,0,0,0,0,t] := by
    funext i
    fin_cases i <;> simp [coordinateVector,Pi.smul_apply,zsmul_eq_mul]
  rw [hn,ht]
  funext i
  fin_cases i <;> simp [Pi.add_apply]

end

end Uniruledness.AbelianCover
