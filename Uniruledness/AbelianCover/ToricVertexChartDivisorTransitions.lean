import Uniruledness.AbelianCover.ToricComplexCartierCocycle

/-!
# Cartier transitions in charts lying over toric vertices
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

variable {M E I : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coordinates for a chart of a complex space mapped to the toric base.
The vertex projection factors the map on the chart target. -/
structure ToricVertexChartData (c : OpenPartialHomeomorph M E) (f : M → toricComplexPoints) where
  vertex : MaximalChart
  coordinates : E → (Fin 3 → ℂ)
  coordinates_analyticAt : ∀ x ∈ c.target, AnalyticAt ℂ coordinates x
  projects : ∀ x ∈ c.target, toricComplexVertexMap vertex (coordinates x) = f (c.symm x)

namespace ToricVertexChartData

variable {c : I → OpenPartialHomeomorph M E} {f : M → toricComplexPoints}
  (D : ∀ i, ToricVertexChartData (c i) f) (d : InvariantDivisor)

/-- Frame change of a pulled-back toric Cartier divisor, evaluated in the
coordinates of the first chart. -/
def transition (i j : I) (x : E) : ℂ :=
  toricComplexDivisorFrameChange d (D i).vertex (D j).vertex ((D i).coordinates x)

theorem image_eq (i j : I) (p : M) (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) :
    toricComplexVertexMap (D i).vertex ((D i).coordinates (c i p)) =
      toricComplexVertexMap (D j).vertex ((D j).coordinates (c j p)) := by
  rw [(D i).projects _ ((c i).map_source hi), (D j).projects _ ((c j).map_source hj),
    (c i).left_inv hi, (c j).left_inv hj]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The evaluated transitions are nonvanishing holomorphic functions on
chart overlaps. -/
theorem transition_analyticAt_ne_zero (i j : I) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ (transition D d i j) x ∧ transition D d i j x ≠ 0 := by
  let p := (c i).symm x
  have hi : p ∈ (c i).source := (c i).map_target hx.1
  have hj : p ∈ (c j).source := hx.2
  have hP := image_eq D i j p hi hj
  rw [(c i).right_inv hx.1] at hP
  let y := (D i).coordinates x
  let z := (D j).coordinates (c j p)
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation (D i).vertex (D j).vertex y z hP
  obtain ⟨hA, hVal⟩ := toricComplexDivisorFrameChange_eq_evaluation d (D i).vertex (D j).vertex y e he
  refine ⟨hA.comp ((D i).coordinates_analyticAt _ hx.1), ?_⟩
  change toricComplexDivisorFrameChange d (D i).vertex (D j).vertex y ≠ 0
  rw [hVal]
  exact inv_ne_zero (((divisorUnitCocycle ℂ d).unit (D i).vertex (D j).vertex).isUnit.map e).ne_zero

theorem transition_cocycle (i j k : I) (p : M)
    (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) (hk : p ∈ (c k).source) :
    transition D d i k (c i p) = transition D d j k (c j p) * transition D d i j (c i p) :=
  toricComplexDivisorFrameChange_cocycle d (D i).vertex (D j).vertex (D k).vertex
    ((D i).coordinates (c i p)) ((D j).coordinates (c j p)) ((D k).coordinates (c k p))
    (image_eq D i j p hi hj) (image_eq D i k p hi hk)

end ToricVertexChartData

end

end Uniruledness.AbelianCover
