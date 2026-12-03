import Uniruledness.AppendixA.LaurentOrders
import Uniruledness.AppendixA.WallTransitions

namespace Uniruledness.AppendixA

open LaurentPolynomial

universe u

variable (R : Type u) [CommRing R]

/-- The left frame as a rational section, expressed in the right frame and its coordinate. -/
noncomputable def wallSectionOnRight (w : WallIndex) (a : Fin 6) : LaurentPolynomial R :=
  LaurentPolynomial.invert (↑((wallRestrictedTransition R w a)⁻¹) : LaurentPolynomial R)

theorem wallSectionOnRight_clutch (w : WallIndex) (a : Fin 6) :
    (1 : LaurentPolynomial R) =
      wallRestrictedFrameChange R w a (LaurentPolynomial.invert (wallSectionOnRight R w a)) := by
  rw [wallRestrictedFrameChange_apply]
  unfold wallSectionOnRight
  rw [LaurentPolynomial.involutive_invert]
  exact (wallRestrictedTransition R w a).val_inv.symm

theorem wallSectionOnRight_eq_T (w : WallIndex) (a : Fin 6) :
    wallSectionOnRight R w a = T ((indexedWallRelation w).coefficient a) := by
  let u := wallRestrictedTransition R w a
  let n := (indexedWallRelation w).coefficient a
  have hu : (↑u : LaurentPolynomial R) = T n := wallRestrictedTransition_eq_T R w a
  have huinv : (↑u⁻¹ : LaurentPolynomial R) = T (-n) := by
    apply u.isUnit.mul_left_cancel
    calc
      (↑u : LaurentPolynomial R) * ↑u⁻¹ = 1 := u.val_inv
      _ = (↑u : LaurentPolynomial R) * T (-n) := by rw [hu, ← T_add, add_neg_cancel, T_zero]
  change LaurentPolynomial.invert (↑u⁻¹ : LaurentPolynomial R) = T n
  rw [huinv, LaurentPolynomial.invert_T, neg_neg]

/-- The degree of the restricted boundary line bundle in the two-chart presentation.
The chosen rational section is the left dual frame and is invertible on the overlap. -/
noncomputable def wallBoundaryDegree (w : WallIndex) (a : Fin 6) : ℤ :=
  orderAtChartOrigin R 1 + orderAtChartOrigin R (wallSectionOnRight R w a)

variable [IsDomain R]

theorem wallBoundaryDegree_eq_coefficient (w : WallIndex) (a : Fin 6) :
    wallBoundaryDegree R w a = (indexedWallRelation w).coefficient a := by
  simp only [wallBoundaryDegree, wallSectionOnRight_eq_T, ← LaurentPolynomial.T_zero (R := R),
    orderAtChartOrigin_T, zero_add]

/-- Any section invertible off the two coordinate origins computes the same degree. -/
theorem wallBoundaryDegree_eq_sectionOrders (w : WallIndex) (a : Fin 6)
    (left right : (LaurentPolynomial R)ˣ)
    (h : (left : LaurentPolynomial R) =
      wallRestrictedTransition R w a * LaurentPolynomial.invert (right : LaurentPolynomial R)) :
    wallBoundaryDegree R w a = orderAtChartOrigin R left + orderAtChartOrigin R right := by
  rw [wallRestrictedTransition_eq_T] at h
  rw [wallBoundaryDegree_eq_coefficient, orderAtChartOrigins_of_transition R left right h]

/-- Degrees of the restrictions of `P = D₂`, `Q = D₁ + D₅`, and `H = D₅`. -/
noncomputable def wallNumericalClass (w : WallIndex) : Ray :=
  ⟨wallBoundaryDegree R w 2, wallBoundaryDegree R w 1 + wallBoundaryDegree R w 5, wallBoundaryDegree R w 5⟩

theorem wallNumericalClass_eq_curveClass (w : WallIndex) :
    wallNumericalClass R w = (indexedWallRelation w).curveClass := by
  simp [wallNumericalClass, WallRelation.curveClass, wallBoundaryDegree_eq_coefficient]

/-- The geometric restriction degrees recover the six numerical classes of (40). -/
theorem wallNumericalClasses_eq :
    ((List.finRange 12).map (wallNumericalClass R)).eraseDups = invariantCurveClasses := by
  have h : (List.finRange 12).map indexedWallRelation = wallRelations := by rfl
  have he : wallNumericalClass R = WallRelation.curveClass ∘ indexedWallRelation :=
    funext (wallNumericalClass_eq_curveClass R)
  simp only [he, ← List.map_map, h, invariantCurveClasses]

theorem positiveOnWallBoundaryDegrees_iff (x y z : Rat) :
    (∀ w : WallIndex, 0 < curveDegree x y z (wallNumericalClass R w)) ↔ 0 < x ∧ 0 < y ∧ 0 < z := by
  rw [← positiveOnWallClasses_iff x y z, ← wallNumericalClasses_eq R]
  constructor
  · intro h c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    exact h w
  · intro h w
    exact h _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨w, by simp, rfl⟩))

end Uniruledness.AppendixA
