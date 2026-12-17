import Uniruledness.AbelianCover.SmoothHalfSpaceCollarCylindricalEnd

/-! A point in the interior of a half-space manifold has a
centered open coordinate chart in the original ambient space. -/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
  [IsManifold (𝓡∂ (d + 1)) ∞ W]

private abbrev X (d : ℕ) (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
    [IsManifold (𝓡∂ (d + 1)) ∞ W] :=
  manifoldInteriorOpen (𝓡∂ (d + 1)) (M := W)

private abbrev V (d : ℕ) := Fin (d + 1) → ℝ

/-- Use a centered interior chart on an open subset of the
original manifold with boundary. -/
def halfSpaceInteriorChartInAmbient (p : X d W) : OpenPartialHomeomorph W (V d) :=
  letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
  let e := (X d W).openPartialHomeomorphSubtypeCoe ⟨p⟩
  let c := chartAt (V d) p
  e.symm.trans (c.trans (Homeomorph.addRight (-c p)).toOpenPartialHomeomorph)

theorem halfSpaceInteriorChartInAmbient_spec (p : X d W) :
    p.val ∈ (halfSpaceInteriorChartInAmbient p).source ∧ halfSpaceInteriorChartInAmbient p p.val = 0 := by
  let := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
  let e := (X d W).openPartialHomeomorphSubtypeCoe ⟨p⟩
  let c := chartAt (V d) p
  have hp : p ∈ e.source := mem_univ _
  have hInv : e.symm p.val = p := e.left_inv hp
  constructor
  · change p.val ∈ (e.symm.trans (c.trans (Homeomorph.addRight (-c p)).toOpenPartialHomeomorph)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_source hp, ?_⟩
    change e.symm p.val ∈ (c.trans (Homeomorph.addRight (-c p)).toOpenPartialHomeomorph).source
    rw [hInv]
    have he : p ∈ c.source := mem_chart_source (V d) p
    simpa using he
  · change c (e.symm p.val) + -c p = 0
    rw [hInv, add_neg_cancel]

end

end Uniruledness.AbelianCover
