import Uniruledness.AbelianCover.NormalizationExceptionalSheetComplexHomeomorph

/-!
# Holomorphic coordinates on the ray-zero toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev T := toricComplexPoints
private abbrev B := toricRayZeroComplexPoints

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a vertex chart containing ray zero, membership in the boundary
is the vanishing of the corresponding coordinate. -/
theorem toricComplexVertexMap_rayZero_iff (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0)
    (z : V) : toricComplexPointSupport (toricComplexVertexMap i z) ∈ rayBoundarySet ℂ 0 ↔ z k = 0 := by
  rw [toricComplexPointSupport, toricComplexPointMorphism_vertex, toricComplexChartEvaluation_mem_rayZero_iff]
  constructor
  · rintro ⟨j, hj, hz⟩
    have h := chartFacet_injective i (hj.trans hk.symm)
    rwa [h] at hz
  · exact fun h => ⟨k, hk, h⟩

/-- Embed the tangential coordinates as the zero section of the vertex chart. -/
def toricRayZeroTangentMap (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) (x : X) : B :=
  ⟨toricComplexVertexMap i ((rayZeroNormalProductEquiv k).symm (x, 0)),
    (toricComplexVertexMap_rayZero_iff i k hk _).mpr (rayZeroNormalProductEquiv_symm_apply_normal k (x, 0))⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tangential chart covers exactly the boundary points in the toric vertex chart. -/
theorem toricRayZeroTangentMap_range (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) :
    range (toricRayZeroTangentMap i k hk) = Subtype.val ⁻¹' range (toricComplexVertexMap i) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_range_self _
  · rintro ⟨z, hz⟩
    let e := rayZeroNormalProductEquiv k
    have hZ : z k = 0 := (toricComplexVertexMap_rayZero_iff i k hk z).mp (hz.symm ▸ q.property)
    have hE : (e z).2 = 0 := hZ
    have h : ((e z).1, (0 : ℂ)) = e z := Prod.ext rfl hE.symm
    refine ⟨(e z).1, Subtype.ext ?_⟩
    change toricComplexVertexMap i (e.symm ((e z).1, 0)) = q.val
    rw [h, e.symm_apply_apply, hz]

/-- The tangential coordinates are an open embedding in the boundary. -/
theorem toricRayZeroTangentMap_openEmbedding (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) :
    IsOpenEmbedding (toricRayZeroTangentMap i k hk) := by
  have hEmbed : IsEmbedding ((Subtype.val : B → T) ∘ toricRayZeroTangentMap i k hk) :=
    (toricComplexVertexMap_openEmbedding i).isEmbedding.comp
      (((rayZeroNormalProductEquiv k).symm.toHomeomorph.isEmbedding).comp (isEmbedding_prodMkLeft (0 : ℂ)))
  refine ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp hEmbed, ?_⟩
  rw [toricRayZeroTangentMap_range]
  exact (toricComplexVertexMap_openEmbedding i).isOpen_range.preimage continuous_subtype_val

/-- The boundary chart obtained by restricting the toric affine coordinates. -/
def toricRayZeroTangentChart (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) :
    OpenPartialHomeomorph B X :=
  ((toricRayZeroTangentMap_openEmbedding i k hk).toOpenPartialHomeomorph _).symm

theorem toricRayZeroTangentChart_source (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) :
    (toricRayZeroTangentChart i k hk).source = Subtype.val ⁻¹' (toricComplexVertexChart i).source := by
  rw [toricComplexVertexChart_source, toricRayZeroTangentChart, OpenPartialHomeomorph.symm_source,
    (toricRayZeroTangentMap_openEmbedding i k hk).toOpenPartialHomeomorph_target,
    toricRayZeroTangentMap_range]

theorem toricRayZeroTangentChart_apply (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0)
    (q : B) (hq : q ∈ (toricRayZeroTangentChart i k hk).source) :
    toricRayZeroTangentChart i k hk q =
      (rayZeroNormalProductEquiv k (toricComplexVertexChart i q.val)).1 := by
  have hRange : q ∈ range (toricRayZeroTangentMap i k hk) := by
    rw [toricRayZeroTangentChart_source, toricComplexVertexChart_source, ← toricRayZeroTangentMap_range] at hq
    exact hq
  obtain ⟨x, rfl⟩ := hRange
  rw [toricRayZeroTangentChart,
    (toricRayZeroTangentMap_openEmbedding i k hk).toOpenPartialHomeomorph_left_inv]
  change x = (rayZeroNormalProductEquiv k (toricComplexVertexChart i
    (toricComplexVertexMap i ((rayZeroNormalProductEquiv k).symm (x, 0))))).1
  rw [toricComplexVertexChart_apply_vertexMap, ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tangential toric vertex charts cover the boundary. -/
theorem toricRayZeroTangentCharts_cover (q : B) :
    ∃ (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0), q ∈ (toricRayZeroTangentChart i k hk).source := by
  obtain ⟨i, z, hz⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
  have hq : toricComplexPointSupport (toricComplexVertexMap i z) ∈ rayBoundarySet ℂ 0 := by
    have hZ : toricComplexVertexMap i z = q.val := hz
    rw [hZ]
    exact q.property
  rw [toricComplexPointSupport, toricComplexPointMorphism_vertex, toricComplexChartEvaluation_mem_rayZero_iff] at hq
  obtain ⟨k, hk, _⟩ := hq
  exact ⟨i, k, hk, by
    rw [toricRayZeroTangentChart_source, toricComplexVertexChart_source]
    exact ⟨z, hz⟩⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transitions of the boundary charts are restrictions of the
holomorphic toric transitions to the tangent coordinates. -/
theorem toricRayZeroTangentChart_transition_analyticAt
    (i j : MaximalChart) (k l : Fin 3) (hk : chartFacet i k = 0) (hl : chartFacet j l = 0)
    (x : X) (hx : x ∈ ((toricRayZeroTangentChart i k hk).symm.trans (toricRayZeroTangentChart j l hl)).source) :
    AnalyticAt ℂ ((toricRayZeroTangentChart i k hk).symm.trans (toricRayZeroTangentChart j l hl)) x := by
  let A := toricRayZeroTangentChart i k hk
  let C := toricRayZeroTangentChart j l hl
  let I := toricComplexVertexChart i
  let J := toricComplexVertexChart j
  let e := rayZeroNormalProductEquiv k
  let f := rayZeroNormalProductEquiv l
  let L := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ X ℂ)
  let R := (ContinuousLinearMap.fst ℂ X ℂ).comp f.toContinuousLinearMap
  let Q := A.symm.trans C
  let P := I.symm.trans J
  have hVal (y : X) : (A.symm y).val = toricComplexVertexMap i (L y) := rfl
  have hMem (y : X) : toricComplexVertexMap i (L y) ∈ I.source := by
    rw [toricComplexVertexChart_source]
    exact mem_range_self _
  have hCoord (y : X) : I (toricComplexVertexMap i (L y)) = L y :=
    toricComplexVertexChart_apply_vertexMap i (L y)
  have hInv (y : X) : I.symm (L y) = (A.symm y).val := by
    rw [← hCoord y, I.left_inv (hMem y), hVal]
  have hJ (y : X) (hy : y ∈ Q.source) : (A.symm y).val ∈ J.source := by
    have h := hy.2
    rwa [show C.source = Subtype.val ⁻¹' J.source from toricRayZeroTangentChart_source j l hl] at h
  have hX : L x ∈ P.source := by
    change L x ∈ I.target ∧ I.symm (L x) ∈ J.source
    rw [hInv x, ← hCoord x]
    exact ⟨I.map_source (hMem x), hJ x hx⟩
  have hNear : (R ∘ P ∘ L : X → X) =ᶠ[𝓝 x] Q := by
    filter_upwards [Q.open_source.eventually_mem hx] with y hy
    change (f (J (I.symm (L y)))).1 = C (A.symm y)
    rw [hInv y]
    exact (toricRayZeroTangentChart_apply j l hl (A.symm y) hy.2).symm
  have hP : AnalyticAt ℂ (P : V → V) (L x) := toricComplexVertexChart_transition_analyticAt i j _ hX
  have hPL : AnalyticAt ℂ (fun y => P (L y)) x := hP.comp (L.analyticAt x)
  have hRPL : AnalyticAt ℂ (fun y => R (P (L y))) x := (R.analyticAt (P (L x))).comp (f := fun y => P (L y)) hPL
  exact hRPL.congr hNear

private abbrev BoundaryChartIndex := {a : MaximalChart × Fin 3 // chartFacet a.1 a.2 = 0}

private def boundaryChart (a : BoundaryChartIndex) : OpenPartialHomeomorph B X :=
  toricRayZeroTangentChart a.val.1 a.val.2 a.property

private theorem boundaryChart_cover (q : B) : ∃ a : BoundaryChartIndex, q ∈ (boundaryChart a).source := by
  obtain ⟨i, k, hk, hq⟩ := toricRayZeroTangentCharts_cover q
  exact ⟨⟨(i, k), hk⟩, hq⟩

/-- The index of the chosen affine vertex chart at a boundary point. -/
def toricRayZeroChartIndexAt (q : B) : BoundaryChartIndex := (boundaryChart_cover q).choose

/-- The normal-zero affine coordinates underlying a tangential chart. -/
def toricRayZeroChartAffineCoordinates (q : B) (x : X) : V :=
  (rayZeroNormalProductEquiv (toricRayZeroChartIndexAt q).val.2).symm (x, 0)

/-- The boundary with the ordinary complex charted topology. -/
def toricRayZeroComplexChartedSpace : ChartedSpace X B where
  atlas := range boundaryChart
  chartAt q := boundaryChart (toricRayZeroChartIndexAt q)
  mem_chart_source q := (boundaryChart_cover q).choose_spec
  chart_mem_atlas q := mem_range_self _

/-- The vertex evaluation of the normal-zero affine coordinates is
the inverse of the chosen boundary chart. -/
theorem toricRayZeroChartAffineCoordinates_vertexMap (q : B) (x : X) :
    letI := toricRayZeroComplexChartedSpace
    toricComplexVertexMap (toricRayZeroChartIndexAt q).val.1 (toricRayZeroChartAffineCoordinates q x) =
      ((chartAt X q).symm x).val :=
  rfl

/-- Taking the complex derivative of a transition in the chosen
tangential atlas is valid throughout the overlap. -/
theorem toricRayZeroChartAt_transition_analyticAt (i j : B) (x : X) :
    letI := toricRayZeroComplexChartedSpace
    x ∈ ((chartAt X i).symm.trans (chartAt X j)).source →
      AnalyticAt ℂ ((chartAt X i).symm.trans (chartAt X j)) x :=
  fun hx => toricRayZeroTangentChart_transition_analyticAt _ _ _ _
    (toricRayZeroChartIndexAt i).property (toricRayZeroChartIndexAt j).property x hx

/-- The boundary complex charts define a two-dimensional complex manifold. -/
theorem toricRayZeroComplexPoints_isComplexManifold :
    letI := toricRayZeroComplexChartedSpace
    IsManifold (𝓘(ℂ, X)) ω B := by
  letI := toricRayZeroComplexChartedSpace
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  intro x hx
  exact (toricRayZeroTangentChart_transition_analyticAt _ _ _ _ i.property j.property x hx.1).contDiffAt.contDiffWithinAt

/-- The same boundary charts define a real analytic manifold with
the orientation supplied by its complex coordinates. -/
theorem toricRayZeroComplexPoints_isRealManifold :
    letI := toricRayZeroComplexChartedSpace
    IsManifold (𝓘(ℝ, X)) ω B := by
  letI := toricRayZeroComplexChartedSpace
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  intro x hx
  exact ((toricRayZeroTangentChart_transition_analyticAt _ _ _ _ i.property j.property x hx.1).restrictScalars
    (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

end

end Uniruledness.AbelianCover
