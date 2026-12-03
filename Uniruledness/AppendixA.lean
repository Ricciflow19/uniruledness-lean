namespace Uniruledness.AppendixA

structure Ray where
  x : Int
  y : Int
  z : Int

def v0 : Ray := ⟨1, 0, 0⟩
def v1 : Ray := ⟨1, -1, 0⟩
def v2 : Ray := ⟨0, 1, 0⟩
def v3 : Ray := ⟨0, 0, 1⟩
def v4 : Ray := ⟨2, -1, -1⟩
def v5 : Ray := ⟨-1, 0, 0⟩

structure ConeGenerators where
  first : Ray
  second : Ray
  third : Ray

/-- The determinant with the three generators as columns. -/
def ConeGenerators.determinant (cone : ConeGenerators) : Int :=
  let a := cone.first
  let b := cone.second
  let c := cone.third
  a.x * (b.y * c.z - b.z * c.y)
    - b.x * (a.y * c.z - a.z * c.y)
    + c.x * (a.y * b.z - a.z * b.y)

/-- The triples listed in equation (36). -/
def maximalConeGenerators : List ConeGenerators :=
  [⟨v2, v3, v5⟩, ⟨v2, v4, v5⟩, ⟨v1, v3, v5⟩, ⟨v1, v4, v5⟩,
   ⟨v0, v2, v3⟩, ⟨v0, v2, v4⟩, ⟨v0, v3, v4⟩, ⟨v1, v3, v4⟩]

theorem maximalConeDeterminants :
    maximalConeGenerators.map ConeGenerators.determinant = [-1, 1, 1, -1, 1, -1, 1, -1] := by
  decide

end Uniruledness.AppendixA
