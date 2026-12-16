import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism

/-! A disjoint union of smooth manifolds is charted by the original
charts carried along each open inclusion. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [∀ i, ChartedSpace E (X i)]

/-- Transport the charts of every summand through its open inclusion. -/
@[instance_reducible]
def sigmaManifoldChartedSpace : ChartedSpace E (Sigma X) where
  atlas := {c | ∃ i : ι, ∃ d ∈ atlas E (X i), c = d.lift_openEmbedding IsOpenEmbedding.sigmaMk}
  chartAt x := (chartAt E x.2).lift_openEmbedding IsOpenEmbedding.sigmaMk
  mem_chart_source x := mem_image_of_mem _ (mem_chart_source E x.2)
  chart_mem_atlas x := ⟨x.1, chartAt E x.2, chart_mem_atlas E x.2, rfl⟩

variable [∀ i, IsManifold 𝓘(ℝ, E) ∞ (X i)]

/-- Each summand retains its smooth structure. Distinct summands
have empty chart intersections. -/
theorem sigmaManifold_isManifold :
    letI := sigmaManifoldChartedSpace (E := E) (X := X)
    IsManifold 𝓘(ℝ, E) ∞ (Sigma X) := by
  let := sigmaManifoldChartedSpace (E := E) (X := X)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, a, ha, rfl⟩ ⟨j, b, hb, rfl⟩
  by_cases h : i = j
  · subst j
    rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
    have h := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, E)) ha hb
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
    exact h.1
  · apply ContDiffOn.mono (s := ∅) contDiffOn_empty
    intro x hx
    have hSrc : Sigma.mk i (a.symm ((𝓘(ℝ, E)).symm x)) ∈ Sigma.mk j '' b.source := hx.1.2
    obtain ⟨y, _, hY⟩ := hSrc
    exact (h (congrArg Sigma.fst hY).symm).elim

/-- The canonical inclusion of each summand is a local diffeomorphism. -/
theorem sigmaManifold_isLocalDiffeomorph_mk (i : ι) :
    letI := sigmaManifoldChartedSpace (E := E) (X := X)
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Sigma.mk i : X i → Sigma X) := by
  let := sigmaManifoldChartedSpace (E := E) (X := X)
  let := sigmaManifold_isManifold (E := E) (X := X)
  exact isLocalDiffeomorph_of_lifted_charts_withCorners 𝓘(ℝ, E) IsOpenEmbedding.sigmaMk
    (fun a ha => ⟨i, a, ha, rfl⟩)

/-- A map defined on a disjoint union is a local diffeomorphism
if its restriction to every summand is. -/
theorem sigmaManifold_isLocalDiffeomorph_of_pieces
    {F P : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
    (f : Sigma X → P) (hf : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (f ∘ Sigma.mk i)) :
    letI := sigmaManifoldChartedSpace (E := E) (X := X)
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  let := sigmaManifoldChartedSpace (E := E) (X := X)
  rintro ⟨i, x⟩
  exact localDiffeomorph_lift_from_piece (fun _ => rfl) x
    (sigmaManifold_isLocalDiffeomorph_mk i x) (hf i x)

end

end Uniruledness.AbelianCover
