import Uniruledness.AbelianCover.FanChowGradedProducts

/-!
# Actual intersections of two distinct boundary divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The fan coordinates of each actual invariant wall curve agree with
the product of its two boundary classes. -/
theorem toricGeometricFanCurveEquiv_wall (w : WallIndex) :
    (toricGeometricFanCurveEquiv K (toricWallChowClass K w)).val =
      chowClass (boundaryClass (indexedWall w).1) * chowClass (boundaryClass (indexedWall w).2) := by
  let z : fanChowCurves :=
    ⟨_,chowClass_mul_mem_fanChowCurves (boundaryClass (indexedWall w).1) (boundaryClass (indexedWall w).2)⟩
  change (toricGeometricFanCurveEquiv K (toricWallChowClass K w)).val = z.val
  apply congrArg Subtype.val
  apply fanChowCurveDegreeEquiv.injective
  change fanCurveDegreeVector (toricGeometricFanCurveEquiv K (toricWallChowClass K w)).val =
    fanCurveDegreeVector z.val
  rw [toricGeometricFanCurveEquiv_pairing]
  funext k
  change toricCurveChowNefDegree K (toricNefBasisAlgebraicLine K k)
    (toricNefBasisAlgebraicLine_nonnegative K k)
    (toricCurveChowClass K (toricIntegralCurveCycle K (toricIntegralWallCurve K w))) =
      fanCurveDegreeVector (chowClass (boundaryClass (indexedWall w).1) *
        chowClass (boundaryClass (indexedWall w).2)) k
  rw [toricCurveChowNefDegree_class,fanCurveDegreeVector_chowClass_mul]
  letI : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
  letI : IsNoetherian (wallCurve K w) := (toricIntegralWallCurve K w).noetherian
  letI : IsProper (wallStructureMap K w) := wallStructureMap_proper K w
  change toricIntegralCurveDegreeVector K (wallCurveInclusion K w) (wallStructureMap K w)
    (wallCurve_coheight_le_one K w) k = _
  rw [toricIntegralCurveDegreeVector_wall,toricNefBasisAlgebraicLine_coordinates,
    wallNumericalClass_eq_curveClass]
  fin_cases w <;> fin_cases k <;> decide

/-- For distinct rays, lying in a common maximal cone is equivalent
to being the two rays of one of the twelve actual walls. -/
theorem distinctBoundaryPair_commonChart_iff (a b : Fin 6) (hab : a ≠ b) :
    (∃ i : MaximalChart, ({a,b} : Finset (Fin 6)) ⊆ chartFacets i) ↔
      ∃ w : WallIndex, wallRays w = ({a,b} : Finset (Fin 6)) := by
  revert hab
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 4096 in
/-- The fan product of two distinct rays not sharing a wall is zero. -/
theorem chowClass_boundaryPair_zero_of_no_wall (a b : Fin 6) (hab : a ≠ b)
    (hn : ¬ ∃ w : WallIndex, wallRays w = ({a,b} : Finset (Fin 6))) :
    chowClass (boundaryClass a) * chowClass (boundaryClass b) = 0 := by
  let z : fanChowCurves :=
    ⟨_,chowClass_mul_mem_fanChowCurves (boundaryClass a) (boundaryClass b)⟩
  change z.val = (0 : fanChowCurves).val
  apply congrArg Subtype.val
  apply fanChowCurveDegreeEquiv.injective
  rw [map_zero]
  change fanCurveDegreeVector z.val = 0
  funext k
  change fanCurveDegreeVector (chowClass (boundaryClass a) * chowClass (boundaryClass b)) k = 0
  rw [fanCurveDegreeVector_chowClass_mul]
  revert hab hn
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide

/-- The geometric curve class of the intersection of two distinct
boundary divisors, which is a reduced wall curve or the empty scheme. -/
def toricBoundaryPairChowClass (a b : Fin 6) : ToricCurveChowGroup K :=
  if h : ∃ w : WallIndex, wallRays w = ({a,b} : Finset (Fin 6)) then
    toricWallChowClass K h.choose
  else 0

/-- The actual scheme-theoretic intersection of two distinct
boundaries is the reduced wall curve when a wall exists. -/
theorem toricBoundaryPair_wall_geometry (a b : Fin 6) (w : WallIndex)
    (h : wallRays w = ({a,b} : Finset (Fin 6))) :
    boundaryIntersection K ({a,b} : Finset (Fin 6)) = wallCurve K w := by
  rw [← h]
  exact (wallCurve_eq_boundaryIntersection K w).symm

/-- When no wall exists, the actual intersection scheme is empty. -/
theorem toricBoundaryPair_empty_geometry (a b : Fin 6) (hab : a ≠ b)
    (hn : ¬ ∃ w : WallIndex, wallRays w = ({a,b} : Finset (Fin 6))) :
    Nonempty (IsInitial (boundaryIntersection K ({a,b} : Finset (Fin 6)))) :=
  boundaryIntersection_not_face_initial K _ (fun h => hn ((distinctBoundaryPair_commonChart_iff a b hab).mp h))

/-- The actual pair intersection agrees integrally with multiplication
of the distinct ray classes in the fan presentation. -/
theorem toricBoundaryPairChowClass_fan (a b : Fin 6) (hab : a ≠ b) :
    (toricGeometricFanCurveEquiv K (toricBoundaryPairChowClass K a b)).val =
      chowClass (boundaryClass a) * chowClass (boundaryClass b) := by
  classical
  unfold toricBoundaryPairChowClass
  split_ifs with h
  · have he := toricGeometricFanCurveEquiv_wall K h.choose
    have hPair : ((indexedWall h.choose).1 = a ∧ (indexedWall h.choose).2 = b) ∨
        ((indexedWall h.choose).1 = b ∧ (indexedWall h.choose).2 = a) := by
      have hR := h.choose_spec
      generalize h.choose = w at hR ⊢
      revert hR hab
      fin_cases a <;> fin_cases b <;> fin_cases w <;> decide
    rcases hPair with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa [h1,h2] using he
    · simpa [h1,h2,mul_comm] using he
  · rw [map_zero]
    exact (chowClass_boundaryPair_zero_of_no_wall a b hab h).symm

end

end Uniruledness.AbelianCover
