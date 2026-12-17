import Uniruledness.AbelianCover.OpenOverlapManifold
import Uniruledness.AbelianCover.LinearBoundaryDiffeomorphism

/-! Boundary preservation for open-overlap gluing when one piece has
no boundary in the common model with corners. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E H : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Nonempty H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H N]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [IsManifold I ∞ N]

private theorem isInteriorPoint_of_lifted_charts {f : M → N} (hf : IsOpenEmbedding f)
    (hAtlas : ∀ c ∈ atlas H M, c.lift_openEmbedding hf ∈ atlas H N) (x : M) :
    I.IsInteriorPoint (f x) ↔ I.IsInteriorPoint x := by
  let c := chartAt H x
  let d := c.lift_openEmbedding hf
  have hx : x ∈ c.source := mem_chart_source H x
  have hfx : f x ∈ d.source := mem_image_of_mem f hx
  have hd : d ∈ atlas H N := hAtlas c (chart_mem_atlas H x)
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hd hfx,
    I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hx]
  have hTarget : (d.extend I).target = (c.extend I).target := by
    rw [OpenPartialHomeomorph.extend_target', OpenPartialHomeomorph.extend_target']
    rfl
  have hApply : d.extend I (f x) = c.extend I x :=
    congrArg I (c.lift_openEmbedding_apply (x := x) hf)
  rw [hTarget, hApply]

/-- For each piece of a smooth gluing, interior points agree with
those of the glued manifold along the inclusion. -/
theorem openOverlapGlue_isInteriorPoint_inclusions (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn I I ∞ e e.source) (hei : ContMDiffOn I I ∞ e.symm e.target) :
    letI := openOverlapChartedSpace (E := H) e
    (∀ x, I.IsInteriorPoint (openOverlapGlueInl e x) ↔ I.IsInteriorPoint x) ∧
      (∀ y, I.IsInteriorPoint (openOverlapGlueInr e y) ↔ I.IsInteriorPoint y) := by
  let := openOverlapChartedSpace (E := H) e
  let := openOverlapGlue_isManifold_withCorners I e he hei
  exact ⟨isInteriorPoint_of_lifted_charts I (openOverlapGlueInl_isOpenEmbedding e)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩),
    isInteriorPoint_of_lifted_charts I (openOverlapGlueInr_isOpenEmbedding e)
      (fun c hc => Or.inr ⟨c, hc, rfl⟩)⟩

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Gluing in a piece consisting only of interior points preserves
the boundary of the other piece via its canonical inclusion. -/
theorem exists_openOverlapGlue_boundaryHomeomorph_of_interiorRight
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn I I ∞ e e.source) (hei : ContMDiffOn I I ∞ e.symm e.target)
    (hN : ∀ y : N, I.IsInteriorPoint y) :
    letI := openOverlapChartedSpace (E := H) e
    ∃ D : I.boundary M ≃ₜ I.boundary (OpenOverlapGlue e),
      ∀ x : I.boundary M, (D x).1 = openOverlapGlueInl e x.1 := by
  let := openOverlapChartedSpace (E := H) e
  obtain ⟨hL, hR⟩ := openOverlapGlue_isInteriorPoint_inclusions I e he hei
  let f (x : I.boundary M) : I.boundary (OpenOverlapGlue e) :=
    ⟨openOverlapGlueInl e x.1, (I.isBoundaryPoint_iff_not_isInteriorPoint _).mpr
      (fun h => ((I.isBoundaryPoint_iff_not_isInteriorPoint _).mp x.2) ((hL x.1).mp h))⟩
  have hf (x : I.boundary M) : (f x).1 = openOverlapGlueInl e x.1 := rfl
  have hEmb : IsEmbedding f :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      ((openOverlapGlueInl_isOpenEmbedding e).isEmbedding.comp IsEmbedding.subtypeVal)
  have hSurj : Surjective f := by
    intro z
    rcases openOverlapGlue_cover e z.1 with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hxB : I.IsBoundaryPoint x := (I.isBoundaryPoint_iff_not_isInteriorPoint _).mpr
        (fun h => (I.isBoundaryPoint_iff_not_isInteriorPoint _).mp z.2 (hx ▸ (hL x).mpr h))
      exact ⟨⟨x, hxB⟩, Subtype.ext hx⟩
    · exact ((I.isBoundaryPoint_iff_not_isInteriorPoint _).mp z.2 (hy ▸ (hR y).mpr (hN y))).elim
  exact ⟨hEmb.toHomeomorphOfSurjective hSurj, hf⟩

set_option maxHeartbeats 4600000 in
/-- The boundary identification for a gluing with an interior piece
is smooth for the common linear boundary model. -/
theorem exists_openOverlapGlue_boundaryDiffeomorph_of_interiorRight
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : LinearBoundaryCoordinates I F) (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn I I ∞ e e.source) (hei : ContMDiffOn I I ∞ e.symm e.target)
    (hN : ∀ y : N, I.IsInteriorPoint y) :
    letI := openOverlapChartedSpace (E := H) e
    letI := openOverlapGlue_isManifold_withCorners I e he hei
    letI := linearBoundaryChartedSpace I B (M := M)
    letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
    ∃ D : I.boundary M ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ I.boundary (OpenOverlapGlue e),
      ∀ x : I.boundary M, (D x).1 = openOverlapGlueInl e x.1 := by
  let := openOverlapChartedSpace (E := H) e
  let := openOverlapGlue_isManifold_withCorners I e he hei
  have hL : IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) :=
    isLocalDiffeomorph_of_lifted_charts_withCorners I (openOverlapGlueInl_isOpenEmbedding e)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩)
  obtain ⟨D, hD⟩ := exists_openOverlapGlue_boundaryHomeomorph_of_interiorRight I e he hei hN
  exact ⟨linearBoundaryDiffeomorph B B hL D hD, hD⟩

end

end Uniruledness.AbelianCover
