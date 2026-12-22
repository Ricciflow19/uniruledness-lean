import Uniruledness.AppendixA.AffineCharts
import Uniruledness.AppendixA.WallRelations

namespace Uniruledness.AppendixA

abbrev WallIndex := Fin 12

def indexedWall (w : WallIndex) : FanWall :=
  fanWalls[w.val]'(by rw [numberOfFanWalls]; exact w.isLt)

def wallRays (w : WallIndex) : Finset (Fin 6) := {(indexedWall w).1, (indexedWall w).2}

private def adjacentCharts (w : WallIndex) : List MaximalChart :=
  (List.finRange 8).filter fun i => decide (wallRays w ⊆ chartFacets i)

private theorem adjacentCharts_length (w : WallIndex) : (adjacentCharts w).length = 2 := by
  fin_cases w <;> decide

/-- The two maximal charts adjacent to a wall, in the order of (36). -/
def wallChart (w : WallIndex) (e : Fin 2) : MaximalChart :=
  (adjacentCharts w)[e.val]'(by rw [adjacentCharts_length]; exact e.isLt)

theorem wallRays_subset_chart (w : WallIndex) (e : Fin 2) : wallRays w ⊆ chartFacets (wallChart w e) := by
  fin_cases w <;> fin_cases e <;> decide

theorem wallChart_ne (w : WallIndex) : wallChart w 0 ≠ wallChart w 1 := by
  fin_cases w <;> decide

theorem wallChart_iff (w : WallIndex) (i : MaximalChart) :
    wallRays w ⊆ chartFacets i ↔ i = wallChart w 0 ∨ i = wallChart w 1 := by
  fin_cases w <;> fin_cases i <;> decide

theorem wallCharts_inter (w : WallIndex) :
    chartFacets (wallChart w 0) ∩ chartFacets (wallChart w 1) = wallRays w := by
  fin_cases w <;> decide

theorem wallCharts_inter_of_ne (w : WallIndex) {e e' : Fin 2} (h : e ≠ e') :
    chartFacets (wallChart w e) ∩ chartFacets (wallChart w e') = wallRays w := by
  fin_cases e <;> fin_cases e'
  · exact (h rfl).elim
  · exact wallCharts_inter w
  · rw [Finset.inter_comm]
    exact wallCharts_inter w
  · exact (h rfl).elim

/-- The coordinate position of the ray outside the wall in an adjacent chart. -/
def wallAxis (w : WallIndex) (e : Fin 2) : Fin 3 :=
  ((List.finRange 3).find? fun k => decide (chartFacet (wallChart w e) k ∉ wallRays w)).getD 0

theorem wallAxis_iff (w : WallIndex) (e : Fin 2) (k : Fin 3) :
    chartFacet (wallChart w e) k ∈ wallRays w ↔ k ≠ wallAxis w e := by
  fin_cases w <;> fin_cases e <;> fin_cases k <;> decide

theorem wallRays_erase (w : WallIndex) (e : Fin 2) :
    (chartFacets (wallChart w e)).erase (chartFacet (wallChart w e) (wallAxis w e)) = wallRays w := by
  fin_cases w <;> fin_cases e <;> decide

def indexedWallRelation (w : WallIndex) : WallRelation :=
  wallRelations[w.val]'(by
    have h : wallRelations.length = 12 := by decide
    rw [h]
    exact w.isLt)

theorem indexedWallRelation_wall (w : WallIndex) : (indexedWallRelation w).wall = indexedWall w := by
  fin_cases w <;> decide

theorem indexedWallRelation_outside (w : WallIndex) :
    (indexedWallRelation w).outside =
      (chartFacet (wallChart w 0) (wallAxis w 0), chartFacet (wallChart w 1) (wallAxis w 1)) := by
  fin_cases w <;> decide

theorem wallAxisCharacters_add (w : WallIndex) :
    faceDenominator (wallChart w 0) (wallRays w) + faceDenominator (wallChart w 1) (wallRays w) = 0 := by
  funext k
  fin_cases w <;> fin_cases k <;> decide

/-- The transition identity holds for wall rays, the two outside rays, and rays absent from both charts. -/
theorem wallRayEquation_transition_character_all (w : WallIndex) (a : Fin 6) :
    faceDenominator (wallChart w 0) ((chartFacets (wallChart w 0)).erase a) =
      faceDenominator (wallChart w 1) ((chartFacets (wallChart w 1)).erase a) +
      (indexedWallRelation w).coefficient a • faceDenominator (wallChart w 0) (wallRays w) := by
  funext k
  fin_cases w <;> fin_cases a <;> fin_cases k <;> decide

/-- The exponent relating the two wall-ray equations is its wall-relation coefficient. -/
theorem wallRayEquation_transition_character (w : WallIndex) (a : Fin 6) (_ha : a ∈ wallRays w) :
    faceDenominator (wallChart w 0) ((chartFacets (wallChart w 0)).erase a) =
      faceDenominator (wallChart w 1) ((chartFacets (wallChart w 1)).erase a) +
      (indexedWallRelation w).coefficient a • faceDenominator (wallChart w 0) (wallRays w) :=
  wallRayEquation_transition_character_all w a

end Uniruledness.AppendixA
