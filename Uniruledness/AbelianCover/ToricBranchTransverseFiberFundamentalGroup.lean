import Uniruledness.AbelianCover.ToricBranchAffineGraphCoordinates
import Uniruledness.AbelianCover.ToricBranchGraphFiberLoops
import Uniruledness.AbelianCover.ToricBranchComplementAffineFundamentalGroup
import Uniruledness.AbelianCover.ToricBranchLineRectangle

/-!
# Surjectivity from the transverse punctured line
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic.Quotient

noncomputable section

private abbrev C₀ := toricBranchComplementInChart 2

private theorem vertexTwo_coordinate_roundtrip (q : C₀) :
    toricComplexVertexMap 2 (toricComplexVertexChart 2 q.val.val) = q.val.val := by
  obtain ⟨z, hz⟩ := q.property
  rw [← hz, toricComplexVertexChart_apply_vertexMap]

private def toricBranchVertexTwoChartHomeomorph : toricBranchAffineComplement ≃ₜ C₀ where
  toFun z := ⟨⟨toricComplexVertexMap 2 z.val, (toricComplexBranchComplement_chart 2 _
    (toricComplexVertexMap_schemePoint 2) z.val).mpr z.property⟩, ⟨z.val, rfl⟩⟩
  invFun q := ⟨toricComplexVertexChart 2 q.val.val, (toricComplexBranchComplement_chart 2 _
    (toricComplexVertexMap_schemePoint 2) _).mp ((vertexTwo_coordinate_roundtrip q).symm ▸ q.val.property)⟩
  left_inv z := Subtype.ext (toricComplexVertexChart_apply_vertexMap 2 z.val)
  right_inv q := Subtype.ext (Subtype.ext (vertexTwo_coordinate_roundtrip q))
  continuous_toFun :=
    (((toricComplexVertexMap_openEmbedding 2).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (toricComplexVertexChart 2).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
    intro q
    rw [toricComplexVertexChart_source]
    exact q.property

private def toricBranchGraphAffineHomeomorph :
    ToricBranchGraphComplement ≃ₜ toricBranchAffineComplement where
  toFun := toricBranchAffineFromGraph
  invFun := toricBranchAffineToGraph
  left_inv := toricBranchAffineToGraph_fromGraph
  right_inv := toricBranchAffineFromGraph_toGraph
  continuous_toFun := toricBranchAffineFromGraph.continuous
  continuous_invFun := toricBranchAffineToGraph.continuous

private def toricBranchGraphChartHomeomorph : ToricBranchGraphComplement ≃ₜ C₀ :=
  toricBranchGraphAffineHomeomorph.trans toricBranchVertexTwoChartHomeomorph

private def transverseRegularBase : ToricBranchGraphRegularBase :=
  ⟨![0, 1], fun i j h => toricBranchLineOffsets_injective
    (neg_injective (by simpa only [toricBranchGraphHeight_transverse] using h))⟩

private def transverseFiberToLine :
    C(ToricBranchGraphFiber transverseRegularBase.val, toricBranchLinePunctured) :=
  ⟨fun w => ⟨w.val, fun i => by
    simpa only [transverseRegularBase, toricBranchGraphHeight_transverse] using w.property i⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The basepoint of the transverse line furnished by the exterior section. -/
def toricBranchLineSectionBasepoint : toricBranchLinePunctured :=
  transverseFiberToLine (toricBranchGraphSectionFiberPoint transverseRegularBase.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 35000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The punctured degree-one transverse line surjects onto the fundamental
group of the whole toric branch complement. -/
theorem toricBranchLinePuncturedMap_fundamentalGroup_surjective :
    Function.Surjective (FundamentalGroup.map toricBranchLinePuncturedMap toricBranchLineSectionBasepoint) := by
  let v := transverseRegularBase
  let s := toricBranchGraphRegularSection v
  let o := toricBranchGraphRegularInclusion s
  let e := toricBranchGraphChartHomeomorph
  let incl : C(C₀, toricComplexBranchComplement) := ⟨Subtype.val, continuous_subtype_val⟩
  let G := incl.comp ⟨e, e.continuous⟩
  intro g
  obtain ⟨h, hh⟩ := toricBranchComplementInChart_fundamentalGroup_surjective 2 (e o) g
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath h)
  let P : Path o o := (p.map e.symm.continuous).cast (e.symm_apply_apply o).symm (e.symm_apply_apply o).symm
  have hP : P.map G.continuous = p.map incl.continuous := by
    apply DFunLike.ext
    intro t
    exact congrArg incl (e.apply_symm_apply (p t))
  obtain ⟨Q, hQ⟩ := toricBranchGraphRegularInclusion_loops_surjective s P
  obtain ⟨R, hR⟩ := toricBranchGraphRegularLoop_homotopic_fiber v Q
  let q := R.map transverseFiberToLine.continuous
  have hq : q.map toricBranchLinePuncturedMap.continuous =
      (R.map (toricBranchGraphFiberInclusion v.val).continuous).map G.continuous :=
    DFunLike.ext _ _ (fun _ => rfl)
  have hFinal : (p.map incl.continuous).Homotopic (q.map toricBranchLinePuncturedMap.continuous) := by
    rw [← hP, hq]
    exact ((hQ.symm.trans hR).map G)
  refine ⟨FundamentalGroup.fromPath (mk q), ?_⟩
  have hFinal' := congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hFinal)
  change mk p = FundamentalGroup.toPath h at hp
  rw [mk_map, hp, mk_map] at hFinal'
  exact hFinal'.symm.trans hh

end

end Uniruledness.AbelianCover
