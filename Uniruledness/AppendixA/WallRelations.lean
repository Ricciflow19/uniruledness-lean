import Lean
import Uniruledness.AppendixA.Polytope

namespace Uniruledness.AppendixA

abbrev FanWall := Fin 6 × Fin 6

def fanWalls : List FanWall :=
  increasingFacetPairs.filter fun (i, j) => isFace [i, j]

/-- For each maximal cone containing the wall, record its third ray. -/
def outsideRays (w : FanWall) : List (Fin 6) :=
  maximalConeIndices.filterMap fun (i, j, k) =>
    let indices := [i, j, k]
    if indices.contains w.1 && indices.contains w.2 then
      indices.find? fun a => a != w.1 && a != w.2
    else
      none

structure WallRelation where
  wall : FanWall
  outside : Fin 6 × Fin 6
  firstCoefficient : Int
  secondCoefficient : Int

/-- Compute A and B in A vᵢ + B vⱼ + vₖ + vₗ = 0.
The first adjacent cone is unimodular, so its determinant equals its inverse. -/
def wallRelationFor (w : FanWall) : Option WallRelation :=
  match outsideRays w with
  | [k, l] =>
    let a := ray w.1
    let b := ray w.2
    let c := ray k
    let d := ray l
    let det := (ConeGenerators.mk a b c).determinant
    some ⟨w, (k, l), -(ConeGenerators.mk d b c).determinant * det,
      -(ConeGenerators.mk a d c).determinant * det⟩
  | _ => none

def wallRelations : List WallRelation := fanWalls.filterMap wallRelationFor

def WallRelation.coefficient (r : WallRelation) (s : Fin 6) : Int :=
  (if s = r.wall.1 then r.firstCoefficient else 0) +
    (if s = r.wall.2 then r.secondCoefficient else 0) +
    (if s = r.outside.1 then 1 else 0) +
    (if s = r.outside.2 then 1 else 0)

def WallRelation.weightedRaySum (r : WallRelation) : Ray :=
  let sumCoordinate (coordinate : Ray → Int) :=
    ((List.finRange 6).map fun s => r.coefficient s * coordinate (ray s)).sum
  ⟨sumCoordinate Ray.x, sumCoordinate Ray.y, sumCoordinate Ray.z⟩

theorem numberOfFanWalls : fanWalls.length = 12 := by decide

theorem wallRelations_cover : wallRelations.map WallRelation.wall = fanWalls := by decide

theorem wallRelations_normalized :
    (wallRelations.all fun r =>
      r.outside.1 != r.outside.2 &&
      r.coefficient r.outside.1 == 1 && r.coefficient r.outside.2 == 1 &&
      r.weightedRaySum == ⟨0, 0, 0⟩) = true := by
  decide

/-- Intersections with P = D₂, Q = D₁ + D₅, and H = D₅, respectively. -/
def WallRelation.curveClass (r : WallRelation) : Ray :=
  ⟨r.coefficient 2, r.coefficient 1 + r.coefficient 5, r.coefficient 5⟩

def invariantCurveClasses : List Ray := (wallRelations.map WallRelation.curveClass).eraseDups

/-- The six vectors of (40), listed in order of their first occurrence among the walls. -/
theorem invariantCurveClasses_eq :
    invariantCurveClasses =
      [⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 2, 2⟩, ⟨0, 1, 0⟩, ⟨1, 2, 1⟩] := by
  decide

/-- A certificate for the nonnegative orthant in (41). -/
theorem curveConeCertificate :
    (invariantCurveClasses.all fun c => decide (0 ≤ c.x ∧ 0 ≤ c.y ∧ 0 ≤ c.z)) = true ∧
      (invariantCurveClasses.contains ⟨1, 0, 0⟩ &&
       invariantCurveClasses.contains ⟨0, 1, 0⟩ &&
       invariantCurveClasses.contains ⟨0, 0, 1⟩) = true := by
  decide

def curveDegree (x y z : Rat) (c : Ray) : Rat :=
  (c.x : Rat) * x + (c.y : Rat) * y + (c.z : Rat) * z

/-- The rational strict dual inequalities of (41). -/
theorem positiveOnWallClasses_iff (x y z : Rat) :
    (∀ c ∈ invariantCurveClasses, 0 < curveDegree x y z c) ↔
      0 < x ∧ 0 < y ∧ 0 < z := by
  rw [invariantCurveClasses_eq]
  constructor
  · intro h
    exact ⟨by simpa [curveDegree, Rat.add_zero, Rat.zero_add] using h ⟨1, 0, 0⟩ (by decide),
      by simpa [curveDegree, Rat.add_zero, Rat.zero_add] using h ⟨0, 1, 0⟩ (by decide),
      by simpa [curveDegree, Rat.add_zero, Rat.zero_add] using h ⟨0, 0, 1⟩ (by decide)⟩
  · rintro ⟨hx, hy, hz⟩ c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [curveDegree] <;> grind

def WallRelation.anticanonicalDegree (r : WallRelation) : Int :=
  ((List.finRange 6).map r.coefficient).sum

theorem namedCurveDegrees :
    (wallRelationFor (0, 2)).map (fun r => (r.curveClass, r.coefficient 0, r.anticanonicalDegree)) =
      some (⟨1, 0, 0⟩, -2, 1) ∧
    (wallRelationFor (1, 3)).map (fun r => (r.curveClass, r.coefficient 5)) =
      some (⟨0, 0, 1⟩, 1) := by
  decide

/-- The numerical congruences of (S3) for the walls (0, 2) and (1, 3). -/
theorem namedCurves_satisfyCongruences :
    (wallRelationFor (0, 2)).map (fun r =>
      (r.coefficient 0 != 0) && (r.anticanonicalDegree % 2 == 1)) = some true ∧
    (wallRelationFor (1, 3)).map (fun r => r.coefficient 5 % 3 != 0) = some true := by
  decide

end Uniruledness.AppendixA
