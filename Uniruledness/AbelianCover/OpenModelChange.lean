import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Postcompose the charts of a smooth manifold by a smooth
identification of the model with an open subset of another model. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E F K H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace K M]
  {I : ModelWithCorners ℝ E K} {J : ModelWithCorners ℝ F H}

variable (e : PartialDiffeomorph I J K H ∞) (he : e.source = univ)

private def modelChangeChart (c : OpenPartialHomeomorph M K) :
    OpenPartialHomeomorph M H :=
  c.trans e.toOpenPartialHomeomorph

omit [ChartedSpace K M] in
@[simp] private theorem modelChangeChart_source (hSource : e.source = univ) (c : OpenPartialHomeomorph M K) :
    (modelChangeChart e c).source = c.source := by
  simp [modelChangeChart, hSource]

/-- The atlas obtained by applying the model change to each source
chart. -/
@[instance_reducible]
def openModelChangeChartedSpace (hSource : e.source = univ) : ChartedSpace H M where
  atlas := modelChangeChart e '' atlas K M
  chartAt x := modelChangeChart e (chartAt K x)
  mem_chart_source x := by
    rw [modelChangeChart_source e hSource (chartAt K x)]
    exact mem_chart_source K x
  chart_mem_atlas x := ⟨chartAt K x, chart_mem_atlas K x, rfl⟩

variable [IsManifold I ∞ M]

private def atlasPartialDiffeomorph (c : OpenPartialHomeomorph M K) (hc : c ∈ atlas K M) :
    PartialDiffeomorph I I M K ∞ :=
  let hc' := (contDiffGroupoid ∞ I).subset_maximalAtlas hc
  { toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc'
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc' }

/-- Smoothness of transitions survives a change to an open subset
of another model with corners. -/
theorem openModelChange_isManifold :
    letI := openModelChangeChartedSpace (M := M) e he
    IsManifold J ∞ M := by
  let := openModelChangeChartedSpace (M := M) e he
  change IsManifold J ∞ M
  refine { compatible := ?_ }
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  let C := (atlasPartialDiffeomorph c hc).trans e
  let D := (atlasPartialDiffeomorph d hd).trans e
  let T := C.symm.trans D
  have hRefl : OpenPartialHomeomorph.refl H ∈ IsManifold.maximalAtlas J ∞ H :=
    (contDiffGroupoid ∞ J).subset_maximalAtlas (chartedSpaceSelf_atlas.mpr rfl)
  change T.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ J
  simpa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.trans_refl,
    OpenPartialHomeomorph.refl_symm] using
    symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hRefl hRefl
      (f := T.toOpenPartialHomeomorph) T.contMDiffOn_toFun T.contMDiffOn_invFun

/-- The change of model leaves the identity map smooth in the forward
direction. -/
theorem contMDiff_id_to_openModelChange :
    letI := openModelChangeChartedSpace (M := M) e he
    ContMDiff I J ∞ (id : M → M) := by
  let := openModelChangeChartedSpace (M := M) e he
  let := openModelChange_isManifold (M := M) e he
  intro x
  let c := chartAt K x
  let d := chartAt H x
  have hx : x ∈ c.source := mem_chart_source K x
  have hdx : x ∈ d.source := mem_chart_source H x
  have hEx : c x ∈ e.source := by rw [he]; exact mem_univ _
  have hC := (contMDiffOn_chart (I := I) (n := ∞) (x := x) x hx).contMDiffAt
    (c.open_source.mem_nhds hx)
  have hE := e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hEx)
  have hD := (contMDiffOn_chart_symm (I := J) (n := ∞) (x := x) (d x)
    (d.map_source hdx)).contMDiffAt (d.open_target.mem_nhds (d.map_source hdx))
  have hCoord : d x = e (c x) := rfl
  rw [hCoord] at hD
  apply (hD.comp x (hE.comp x hC)).congr_of_eventuallyEq
  filter_upwards [d.open_source.eventually_mem hdx] with y hy
  exact (d.left_inv hy).symm

/-- The change of model leaves the identity map smooth in the reverse
direction. -/
theorem contMDiff_id_from_openModelChange :
    letI := openModelChangeChartedSpace (M := M) e he
    ContMDiff J I ∞ (id : M → M) := by
  let := openModelChangeChartedSpace (M := M) e he
  let := openModelChange_isManifold (M := M) e he
  intro x
  let c := chartAt K x
  let d := chartAt H x
  have hx : x ∈ c.source := mem_chart_source K x
  have hdx : x ∈ d.source := mem_chart_source H x
  have hEx : c x ∈ e.source := by rw [he]; exact mem_univ _
  have hC := (contMDiffOn_chart_symm (I := I) (n := ∞) (x := x) (c x)
    (c.map_source hx)).contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hD := (contMDiffOn_chart (I := J) (n := ∞) (x := x) x hdx).contMDiffAt
    (d.open_source.mem_nhds hdx)
  have hE := e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds (e.map_source hEx))
  have hCoord : d x = e (c x) := rfl
  rw [← hCoord] at hE
  have hEx' : e.symm (d x) = c x := hCoord ▸ e.left_inv hEx
  rw [← hEx'] at hC
  apply (hC.comp x (hE.comp x hD)).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  change y = c.symm (e.symm (e (c y)))
  have hEy : c y ∈ e.source := by rw [he]; exact mem_univ _
  exact ((congrArg c.symm (e.left_inv hEy)).trans (c.left_inv hy)).symm

end

end Uniruledness.AbelianCover
