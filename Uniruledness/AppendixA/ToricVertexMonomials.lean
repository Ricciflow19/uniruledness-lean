import Uniruledness.AppendixA.OverlapGeneration

/-!
# Vertex ratios in the maximal toric charts

Inverting a vertex ratio also inverts the common-face denominator. The ratio between adjacent vertices is a positive
power of the primitive coordinate in the edge direction.
-/

namespace Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]

/-- The adjacent vertex reached in each of the three primitive chart directions. -/
def chartEdgeNeighbor : MaximalChart → Fin 3 → MaximalChart :=
  ![![2, 1, 4],
    ![3, 0, 5],
    ![0, 3, 7],
    ![1, 2, 7],
    ![0, 6, 5],
    ![1, 6, 4],
    ![7, 5, 4],
    ![6, 3, 2]]

/-- The lattice length of each edge from each vertex. -/
def chartEdgeLength : MaximalChart → Fin 3 → ℕ :=
  ![![4, 5, 2],
    ![4, 5, 2],
    ![4, 1, 1],
    ![4, 1, 1],
    ![2, 1, 1],
    ![2, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1]]

theorem chartEdgeLength_pos (i : MaximalChart) (r : Fin 3) : 0 < chartEdgeLength i r := by
  fin_cases i <;> fin_cases r <;> decide

/-- An edge difference is the chart generator times the positive lattice length. -/
theorem separatingCharacter_edge (i : MaximalChart) (r : Fin 3) :
    separatingCharacter i (chartEdgeNeighbor i r) = chartEdgeLength i r • dualCharacter i r := by
  funext k
  fin_cases i <;> fin_cases r <;> fin_cases k <;> decide

theorem separatingCharacter_mem_chart (i j : MaximalChart) :
    separatingCharacter i j ∈ characterMonoid (chartFacets i) := by
  intro a ha
  rw [separatingCharacter_pairing, show facetSlack (chartVertex i) a = 0 by
    simpa [ha] using chartVertex_slack i a, sub_zero]
  by_cases hj : a ∈ chartFacets j
  · simp [show facetSlack (chartVertex j) a = 0 by simpa [hj] using chartVertex_slack j a]
  · have hs : 0 < facetSlack (chartVertex j) a := by simpa [hj] using chartVertex_slack j a
    exact hs.le

/-- The vertex ratio written as a monomial on the first chart. -/
noncomputable def vertexChangeMonomial (i j : MaximalChart) : ChartRing R (chartFacets i) :=
  AddMonoidAlgebra.single ⟨separatingCharacter i j, separatingCharacter_mem_chart i j⟩ 1

/-- Localizing at the vertex ratio inverts the common-face denominator. -/
theorem faceMonomial_dvd_vertexChangeMonomial (i j : MaximalChart) :
    faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartOverlap i j) ∣
      vertexChangeMonomial R i j := by
  let t := chartOverlap i j
  have hd : separatingCharacter i j - faceDenominator i t ∈ characterMonoid (chartFacets i) := by
    intro a ha
    rw [map_sub, separatingCharacter_pairing, faceDenominator_pairing ha,
      show facetSlack (chartVertex i) a = 0 by simpa [ha] using chartVertex_slack i a, sub_zero]
    by_cases hj : a ∈ chartFacets j
    · have hm : a ∈ t := Finset.mem_inter.mpr ⟨ha, hj⟩
      have hz : facetSlack (chartVertex j) a = 0 := by simpa [hj] using chartVertex_slack j a
      simp [hm, hz]
    · have hm : a ∉ t := fun h => hj (Finset.mem_inter.mp h).2
      have hp : 0 < facetSlack (chartVertex j) a := by simpa [hj] using chartVertex_slack j a
      rw [if_neg hm]
      omega
  refine ⟨AddMonoidAlgebra.single ⟨separatingCharacter i j - faceDenominator i t, hd⟩ 1, ?_⟩
  unfold faceMonomial vertexChangeMonomial
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  apply congrArg (fun m : characterMonoid (chartFacets i) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change separatingCharacter i j = faceDenominator i t + (separatingCharacter i j - faceDenominator i t)
  abel

/-- The primitive character along one coordinate of a maximal chart, as a monomial. -/
noncomputable def chartCoordinateMonomial (i : MaximalChart) (r : Fin 3) :
    ChartRing R (chartFacets i) :=
  AddMonoidAlgebra.single ⟨dualCharacter i r, by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    rw [dualCharacter_pairing]
    split <;> decide⟩ 1

theorem maximalChartRingEquiv_coordinateMonomial (i : MaximalChart) (r : Fin 3) :
    maximalChartRingEquiv R i (chartCoordinateMonomial R i r) = MvPolynomial.X r := by
  rw [chartCoordinateMonomial, maximalChartRingEquiv_single, MvPolynomial.X]
  apply congrArg (fun p : Fin 3 →₀ ℕ => MvPolynomial.monomial p (1 : R))
  apply Finsupp.ext
  intro j
  change (rayPairing (chartFacet i j) (dualCharacter i r)).toNat = (Finsupp.single r 1) j
  rw [dualCharacter_pairing]
  by_cases h : r = j <;> simp [h, eq_comm]

@[simp]
theorem vertexChangeMonomial_self (i : MaximalChart) : vertexChangeMonomial R i i = 1 := by
  rw [vertexChangeMonomial, AddMonoidAlgebra.one_def]
  apply congrArg (fun m : characterMonoid (chartFacets i) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change separatingCharacter i i = 0
  simp [separatingCharacter]

/-- In the common chart, the adjacent vertex ratio is a power of a chart coordinate. -/
theorem vertexChangeMonomial_edge (i j : MaximalChart) (r : Fin 3) :
    restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
        (vertexChangeMonomial R i j) *
      (restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
        (chartCoordinateMonomial R j r)) ^ chartEdgeLength j r =
    restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
      (vertexChangeMonomial R i (chartEdgeNeighbor j r)) := by
  simp only [vertexChangeMonomial, chartCoordinateMonomial, restrictChartRing_single,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
  apply congrArg (fun m : characterMonoid (chartOverlap i j) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change separatingCharacter i j + chartEdgeLength j r • dualCharacter j r =
    separatingCharacter i (chartEdgeNeighbor j r)
  rw [← separatingCharacter_edge]
  unfold separatingCharacter
  abel

end Uniruledness.AppendixA
