namespace Uniruledness.AppendixA

structure Ray where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def Ray.dot (a b : Ray) : Int := a.x * b.x + a.y * b.y + a.z * b.z

def v0 : Ray := ⟨1, 0, 0⟩
def v1 : Ray := ⟨1, -1, 0⟩
def v2 : Ray := ⟨0, 1, 0⟩
def v3 : Ray := ⟨0, 0, 1⟩
def v4 : Ray := ⟨2, -1, -1⟩
def v5 : Ray := ⟨-1, 0, 0⟩

def ray (i : Fin 6) : Ray :=
  match i.val with
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => v5

abbrev FacetTriple := Fin 6 × Fin 6 × Fin 6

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

/-- The triples listed in equation (36), in their original order. -/
def maximalConeIndices : List FacetTriple :=
  [(2, 3, 5), (2, 4, 5), (1, 3, 5), (1, 4, 5),
   (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 3, 4)]

def maximalConeGenerators : List ConeGenerators :=
  maximalConeIndices.map fun (i, j, k) => ⟨ray i, ray j, ray k⟩

theorem maximalConeDeterminants :
    maximalConeGenerators.map ConeGenerators.determinant = [-1, 1, 1, -1, 1, -1, 1, -1] := by
  decide

end Uniruledness.AppendixA
