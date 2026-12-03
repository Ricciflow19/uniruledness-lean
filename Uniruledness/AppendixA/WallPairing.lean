import Uniruledness.AppendixA.IntersectionArithmetic
import Uniruledness.AppendixA.WallDegrees

namespace Uniruledness.AppendixA

open scoped BigOperators

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The degree pairing of a boundary divisor combination with a geometric wall curve. -/
noncomputable def wallCombinationDegree (d : InvariantDivisor) (w : WallIndex) : ℤ :=
  ∑ a, d a * wallBoundaryDegree R w a

private theorem wallCoefficient_eq_boundaryPairing (w : WallIndex) (a : Fin 6) :
    (indexedWallRelation w).coefficient a = (boundaryClass a).dot (indexedWallRelation w).curveClass := by
  fin_cases w <;> fin_cases a <;> decide

private theorem classCoordinates_dot (d : InvariantDivisor) (c : Ray) :
    (classCoordinates d).dot c = ∑ a, d a * (boundaryClass a).dot c := by
  simp [Fin.sum_univ_succ, Ray.dot, classCoordinates, boundaryClass, boundaryDivisor]
  ring

/-- The geometric degree pairing factors through the three divisor coordinates. -/
theorem wallCombinationDegree_eq_pairing (d : InvariantDivisor) (w : WallIndex) :
    wallCombinationDegree R d w = (classCoordinates d).dot (wallNumericalClass R w) := by
  rw [wallCombinationDegree, classCoordinates_dot, wallNumericalClass_eq_curveClass]
  apply Finset.sum_congr rfl
  intro a _
  rw [wallBoundaryDegree_eq_coefficient, wallCoefficient_eq_boundaryPairing]

/-- The common kernel of the degrees on the twelve wall curves is the character-divisor lattice. -/
theorem wallCombinationDegree_kernel (d : InvariantDivisor) :
    (∀ w : WallIndex, wallCombinationDegree R d w = 0) ↔ ∃ m : Ray, characterDivisor m = d := by
  rw [← classCoordinates_eq_zero_iff]
  constructor
  · intro h
    have hp : ∃ w : WallIndex, (indexedWallRelation w).curveClass = ⟨1, 0, 0⟩ := by decide
    have hq : ∃ w : WallIndex, (indexedWallRelation w).curveClass = ⟨0, 1, 0⟩ := by decide
    have hh : ∃ w : WallIndex, (indexedWallRelation w).curveClass = ⟨0, 0, 1⟩ := by decide
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    obtain ⟨r, hr⟩ := hh
    simp only [wallCombinationDegree_eq_pairing R, wallNumericalClass_eq_curveClass R] at h
    have hx : (classCoordinates d).x = 0 := by simpa [hp, Ray.dot] using h p
    have hy : (classCoordinates d).y = 0 := by simpa [hq, Ray.dot] using h q
    have hz : (classCoordinates d).z = 0 := by simpa [hr, Ray.dot] using h r
    cases hc : classCoordinates d with
    | mk x y z =>
        simp only [hc, Ray.x, Ray.y, Ray.z] at hx hy hz
        simp [hx, hy, hz]
  · intro h w
    simp [wallCombinationDegree_eq_pairing, h, Ray.dot]

/-- The geometric degree of a third boundary along a wall recovers the mixed cubic entry. -/
theorem boundaryCubic_eq_wallDegree (w : WallIndex) (a : Fin 6) :
    appendixACubicIntersections.degree (boundaryClass (indexedWall w).1)
      (boundaryClass (indexedWall w).2) (boundaryClass a) = wallBoundaryDegree R w a := by
  rw [wallBoundaryDegree_eq_coefficient]
  fin_cases w <;> fin_cases a <;> decide

end Uniruledness.AppendixA
