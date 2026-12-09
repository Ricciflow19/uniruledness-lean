import Uniruledness.AppendixA.ToricBoundarySections

/-!
# The geometric Weil classes of torus-invariant divisors
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry

universe u

variable (K : Type u) [Field K]

local instance invariantWeil_toricIntegral : IsIntegral (toricScheme K) :=
  toricScheme_isIntegral K

local instance invariantWeil_toricNoetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The class of the geometric prime Weil divisor of a ray. -/
noncomputable def toricRayWeilClass (a : Fin 6) : WeilDivisorClassGroup (X := toricScheme K) :=
  QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range (toricRayWeilDivisor K a)

private theorem invariantWeilClass_add (d e : InvariantDivisor) :
    toricCocycleWeilClass K (divisorUnitCocycle K (d + e)) =
      toricCocycleWeilClass K (divisorUnitCocycle K d) +
        toricCocycleWeilClass K (divisorUnitCocycle K e) := by
  have h : (divisorUnitCocycle K (d + e)).coordinates =
      ((divisorUnitCocycle K d).tensor (divisorUnitCocycle K e)).coordinates := by
    rw [ToricUnitCocycle.coordinates_divisor, ToricUnitCocycle.coordinates_tensor,
      ToricUnitCocycle.coordinates_divisor, ToricUnitCocycle.coordinates_divisor]
    simp only [classCoordinates, Pi.add_apply, Ray.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  exact (toricCocycleWeilClass_eq_of_coordinates K h).trans (toricCocycleWeilClass_tensor K _ _)

/-- The additive map from invariant divisors to the geometric Weil class group. -/
noncomputable def invariantWeilClass : InvariantDivisor →+ WeilDivisorClassGroup (X := toricScheme K) where
  toFun d := toricCocycleWeilClass K (divisorUnitCocycle K d)
  map_zero' := by
    have h := invariantWeilClass_add K (0 : InvariantDivisor) 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_add' := invariantWeilClass_add K

@[simp]
theorem invariantWeilClass_boundary (a : Fin 6) :
    invariantWeilClass K (boundaryDivisor a) = toricRayWeilClass K a :=
  toricCocycleWeilClass_boundary K a

/-- The invariant divisor of a character has trivial Weil divisor class. -/
theorem invariantWeilClass_character (m : Ray) :
    invariantWeilClass K (characterDivisor m) = 0 := by
  have h : (divisorUnitCocycle K (characterDivisor m)).coordinates =
      (divisorUnitCocycle K (0 : InvariantDivisor)).coordinates := by
    rw [ToricUnitCocycle.coordinates_divisor, ToricUnitCocycle.coordinates_divisor,
      classCoordinates_characterDivisor]
    decide
  exact (toricCocycleWeilClass_eq_of_coordinates K h).trans ((invariantWeilClass K).map_zero)

/-- Any invariant divisor maps to the sum of its coefficients times the ray classes. -/
theorem invariantWeilClass_eq_sum (d : InvariantDivisor) :
    invariantWeilClass K d = ∑ a : Fin 6, d a • toricRayWeilClass K a := by
  have h : ∑ a : Fin 6, d a • boundaryDivisor a = d := by
    funext b
    simp [boundaryDivisor, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
  calc
    _ = invariantWeilClass K (∑ a : Fin 6, d a • boundaryDivisor a) :=
      congrArg (invariantWeilClass K) h.symm
    _ = _ := by simp only [map_sum, map_zsmul, invariantWeilClass_boundary]

/-- The three coordinates express the invariant Weil class in the geometric ray classes. -/
theorem invariantWeilClass_eq_coordinates (d : InvariantDivisor) :
    invariantWeilClass K d =
      (classCoordinates d).x • toricRayWeilClass K 2 +
        (classCoordinates d).y • (toricRayWeilClass K 1 + toricRayWeilClass K 5) +
        (classCoordinates d).z • toricRayWeilClass K 5 := by
  let p := classCoordinates d
  have h : (divisorUnitCocycle K d).coordinates =
      (divisorUnitCocycle K (liftCoordinates p)).coordinates := by
    rw [ToricUnitCocycle.coordinates_divisor, ToricUnitCocycle.coordinates_divisor,
      classCoordinates_lift]
  have hLift : liftCoordinates p =
      p.x • boundaryDivisor 2 + p.y • (boundaryDivisor 1 + boundaryDivisor 5) +
        p.z • boundaryDivisor 5 := by
    funext i
    fin_cases i <;> simp [liftCoordinates, boundaryDivisor, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
  calc
    _ = invariantWeilClass K (liftCoordinates p) := toricCocycleWeilClass_eq_of_coordinates K h
    _ = _ := by
      rw [hLift]
      simp only [map_add, map_zsmul, invariantWeilClass_boundary, p]

end Uniruledness.AppendixA
