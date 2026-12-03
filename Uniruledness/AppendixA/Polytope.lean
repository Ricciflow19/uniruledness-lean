import Uniruledness.AppendixA

namespace Uniruledness.AppendixA

/-- The facet inequalities in (34) are `ray i · p + facetSupport i ≥ 0`. -/
def facetSupport (i : Fin 6) : Int :=
  match i.val with
  | 1 => 2
  | 4 => 1
  | 5 => 2
  | _ => 0

def facetSlack (p : Ray) (i : Fin 6) : Int := (ray i).dot p + facetSupport i

def activeFacets (p : Ray) : List (Fin 6) :=
  (List.finRange 6).filter fun i => facetSlack p i == 0

/-- The integral points corresponding to the cones in (36). -/
def listedVertices : List Ray :=
  [⟨2, 0, 0⟩, ⟨2, 0, 5⟩, ⟨2, 4, 0⟩, ⟨2, 4, 1⟩,
   ⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 3, 0⟩]

theorem listedVertices_feasible :
    (listedVertices.all fun p => (List.finRange 6).all fun i => decide (0 ≤ facetSlack p i)) =
      true := by
  decide

theorem listedVertices_activeFacets :
    listedVertices.map activeFacets = maximalConeIndices.map (fun (i, j, k) => [i, j, k]) := by
  decide

private def increasingFacetTriples : List FacetTriple :=
  let facets := List.finRange 6
  facets.flatMap fun i =>
    (facets.filter fun j => decide (i < j)).flatMap fun j =>
      (facets.filter fun k => decide (j < k)).map fun k => (i, j, k)

/-- Test the three active equations using Cramer's rule. Multiplying each slack numerator
by the nonzero determinant tests its sign without dividing integers. -/
def feasibleIntersection (triple : FacetTriple) : Bool :=
  let (i, j, k) := triple
  let a := ray i
  let b := ray j
  let c := ray k
  let x : Ray := ⟨a.x, b.x, c.x⟩
  let y : Ray := ⟨a.y, b.y, c.y⟩
  let z : Ray := ⟨a.z, b.z, c.z⟩
  let rhs : Ray := ⟨-facetSupport i, -facetSupport j, -facetSupport k⟩
  let det := (ConeGenerators.mk x y z).determinant
  let numerator : Ray := ⟨(ConeGenerators.mk rhs y z).determinant,
    (ConeGenerators.mk x rhs z).determinant, (ConeGenerators.mk x y rhs).determinant⟩
  det != 0 && (List.finRange 6).all fun l =>
    decide (0 ≤ ((ray l).dot numerator + facetSupport l * det) * det)

def feasibleFacetTriples : List FacetTriple :=
  increasingFacetTriples.filter feasibleIntersection

/-- The feasible independent triples, listed in lexicographic order. -/
theorem feasibleFacetTriples_eq :
    feasibleFacetTriples =
      [(0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 3, 4),
       (1, 3, 5), (1, 4, 5), (2, 3, 5), (2, 4, 5)] := by
  decide

def isFace (indices : List (Fin 6)) : Bool :=
  maximalConeIndices.any fun (i, j, k) => indices.all fun a => [i, j, k].contains a

private def increasingFacetPairs : List (Fin 6 × Fin 6) :=
  let facets := List.finRange 6
  facets.flatMap fun i => (facets.filter fun j => decide (i < j)).map fun j => (i, j)

/-- The degree-two nonfaces in (42). -/
theorem nonfacePairs :
    increasingFacetPairs.filter (fun (i, j) => !isFace [i, j]) =
      [(0, 1), (0, 5), (1, 2)] := by
  decide

/-- The degree-three nonfaces in (42) that have no degree-two nonface. -/
theorem minimalNonfaceTriples :
    increasingFacetTriples.filter (fun (i, j, k) =>
      !isFace [i, j, k] && isFace [i, j] && isFace [i, k] && isFace [j, k]) =
      [(2, 3, 4), (3, 4, 5)] := by
  decide

end Uniruledness.AppendixA
