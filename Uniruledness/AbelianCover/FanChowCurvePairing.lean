import Uniruledness.AbelianCover.ToricGeometricCurveChowEquiv
import Uniruledness.AppendixA.ChowIntersections

/-!
# Integral comparison of the degree-two fan subgroup with actual curve classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

/-- Degree-two elements expressed in the monomial basis P², PH, H². -/
def fanCurveMonomials : (Fin 3 → ℤ) →+ FanChowRing where
  toFun d := d 0 • chowBasisElement 4 + d 1 • chowBasisElement 5 + d 2 • chowBasisElement 6
  map_zero' := by simp
  map_add' d e := by simp only [Pi.add_apply,add_zsmul]; abel

/-- The homogeneous degree-two subgroup of the fan presentation. -/
def fanChowCurves : AddSubgroup FanChowRing := fanCurveMonomials.range

/-- Pair a fan element against the three nef divisor generators. -/
def fanCurveDegreeVector : FanChowRing →+ (Fin 3 → ℤ) where
  toFun z k := chowDegree (chowGenerator k * z)
  map_zero' := by funext k; simp
  map_add' a b := by funext k; simp [mul_add]

theorem chowDegree_generator_mul_basis (k : Fin 3) (i : Fin 8) :
    chowDegree (chowGenerator k * chowBasisElement i) = chowMultiplication k 7 i := by
  rw [chowGenerator_mul_basisElement]
  change chowCoordinates (chowCombination fun j => chowMultiplication k j i) 7 = _
  rw [chowCoordinates_combination]

set_option maxRecDepth 4096 in
theorem fanCurveDegreeVector_monomials (d : Fin 3 → ℤ) :
    fanCurveDegreeVector (fanCurveMonomials d) =
      ![d 1 + 2 * d 2, d 0 + 2 * d 1 + 4 * d 2, d 0 + 2 * d 1 + 3 * d 2] := by
  funext k
  change chowDegree (chowGenerator k *
    (d 0 • chowBasisElement 4 + d 1 • chowBasisElement 5 + d 2 • chowBasisElement 6)) = _
  have hs (n : ℤ) (i : Fin 8) :
      chowDegree (chowGenerator k * (n • chowBasisElement i)) =
        n * chowDegree (chowGenerator k * chowBasisElement i) := by
    have he : chowGenerator k * (n • chowBasisElement i) =
        n • (chowGenerator k * chowBasisElement i) := by
      simp only [zsmul_eq_mul]
      ring
    rw [he,map_zsmul,zsmul_eq_mul]
    rfl
  simp only [mul_add,map_add,hs,chowDegree_generator_mul_basis]
  fin_cases k <;> simp [chowMultiplication,coordinateVector] <;> ring

/-- The inverse of the unimodular matrix of intersections between
the three divisor and three degree-two monomial bases. -/
def fanCurveClassOfDegrees (d : Fin 3 → ℤ) : FanChowRing :=
  fanCurveMonomials ![d 1 - 2 * d 0, d 0 - 2 * d 1 + 2 * d 2, d 1 - d 2]

theorem fanCurveClassOfDegrees_mem (d : Fin 3 → ℤ) :
    fanCurveClassOfDegrees d ∈ fanChowCurves :=
  ⟨_,rfl⟩

theorem fanCurveDegreeVector_classOfDegrees (d : Fin 3 → ℤ) :
    fanCurveDegreeVector (fanCurveClassOfDegrees d) = d := by
  rw [fanCurveClassOfDegrees,fanCurveDegreeVector_monomials]
  funext k
  fin_cases k <;> simp <;> ring

theorem fanCurveClassOfDegrees_monomials (d : Fin 3 → ℤ) :
    fanCurveClassOfDegrees (fanCurveDegreeVector (fanCurveMonomials d)) = fanCurveMonomials d := by
  rw [fanCurveDegreeVector_monomials,fanCurveClassOfDegrees]
  congr 1
  funext k
  fin_cases k <;> simp <;> ring

theorem fanCurveClassOfDegrees_degreeVector (z : fanChowCurves) :
    fanCurveClassOfDegrees (fanCurveDegreeVector z.val) = z.val := by
  obtain ⟨d,hd⟩ := z.property
  rw [← hd,fanCurveClassOfDegrees_monomials]

/-- Intrinsic degree coordinates are an integral additive
isomorphism on the homogeneous degree-two part of the fan ring. -/
def fanChowCurveDegreeEquiv : fanChowCurves ≃+ (Fin 3 → ℤ) :=
  AddEquiv.ofBijective (fanCurveDegreeVector.comp fanChowCurves.subtype) ⟨by
    intro a b h
    apply Subtype.ext
    change fanCurveDegreeVector a.val = fanCurveDegreeVector b.val at h
    rw [← fanCurveClassOfDegrees_degreeVector a,← fanCurveClassOfDegrees_degreeVector b,h],by
    intro d
    exact ⟨⟨fanCurveClassOfDegrees d,fanCurveClassOfDegrees_mem d⟩,fanCurveDegreeVector_classOfDegrees d⟩⟩

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

/-- The actual curve Chow group is integrally identified with the
homogeneous degree-two subgroup of the fan ring. -/
def toricGeometricFanCurveEquiv : ToricCurveChowGroup K ≃+ fanChowCurves :=
  (toricGeometricCurveChowEquiv K).trans fanChowCurveDegreeEquiv.symm

theorem toricGeometricFanCurveEquiv_pairing (z : ToricCurveChowGroup K) :
    fanCurveDegreeVector (toricGeometricFanCurveEquiv K z).val = toricCurveChowDegreeVector K z := by
  change fanChowCurveDegreeEquiv (fanChowCurveDegreeEquiv.symm (toricGeometricCurveChowEquiv K z)) = _
  rw [AddEquiv.apply_symm_apply,toricGeometricCurveChowEquiv_apply]

end

end Uniruledness.AbelianCover
