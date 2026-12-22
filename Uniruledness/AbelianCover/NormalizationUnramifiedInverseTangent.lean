import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Uniruledness.AbelianCover.NormalizationUnramifiedTangentFrames

/-!
# Continuous inverse tangent framings on the unramified domains
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- Reconstruct a tangent vector from its coordinates in a fixed
unramified projection chart. -/
def normalizationProjectionInVertex_inverseTangent (i : MaximalChart)
    (p : normalizationComplexPoints × V) :
    letI := normalizationComplexAnalyticChartedSpace
    TangentBundle (𝓘(ℂ, V)) normalizationComplexPoints := by
  letI := normalizationComplexAnalyticChartedSpace
  exact ⟨p.1, (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) p.1).inverse p.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse differential coordinates give a continuous family of
tangent vectors. Locally this is the tangent map of an inverse chart. -/
theorem normalizationProjectionInVertex_inverseTangent_continuousOn (i : MaximalChart) :
    letI := normalizationComplexAnalyticChartedSpace
    letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
    ContinuousOn (normalizationProjectionInVertex_inverseTangent i)
      ((normalizationComplexProjection ⁻¹'
        (toricComplexBranchComplement ∩ (toricComplexVertexChart i).source)) ×ˢ univ) := by
  letI := normalizationComplexAnalyticChartedSpace
  letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
  let I := 𝓘(ℂ, V)
  let f := normalizationProjectionInVertex i
  intro p hp
  have hUnramified : normalizationComplexProjection p.1 ∈ toricComplexBranchComplement := hp.1.1
  have hBase : normalizationComplexProjection p.1 ∈ (toricComplexVertexChart i).source := hp.1.2
  rw [toricComplexVertexChart_source] at hBase
  obtain ⟨z, hz⟩ := hBase
  obtain ⟨A, hA, _, hCoord⟩ :=
    normalizationProjectionInVertex_exists_analyticChart i p.1 hUnramified z hz.symm
  have hAtlas : A.chart ∈ IsManifold.maximalAtlas I 1 normalizationComplexPoints :=
    IsManifold.maximalAtlas_subset_of_le (by simp) A.mem_maximalAtlas
  let C := A.chart.extend I
  let g : V → normalizationComplexPoints := C.symm
  let T := tangentBundleModelSpaceHomeomorph I
  have hRange : range I = univ := range_id
  have hLocal (q : normalizationComplexPoints) (hq : q ∈ A.chart.source) (v : V) :
      normalizationProjectionInVertex_inverseTangent i (q, v) =
        tangentMap I I g (T.symm (f q, v)) := by
    have hNear : f =ᶠ[𝓝 q] (C : normalizationComplexPoints → V) := by
      filter_upwards [A.chart.open_source.eventually_mem hq] with q' hq'
      exact hCoord q' hq'
    have hDer := mfderiv_toModel_eq_of_eventuallyEq (I := 𝓘(ℂ, V)) hNear
    have hArg : f q = C q := hCoord q hq
    have hCSource : q ∈ C.source := by simpa [C] using hq
    have hLeft := mfderiv_extend_comp_mfderivWithin_extend_symm' hAtlas hCSource
    have hRight := mfderivWithin_extend_symm_comp_mfderiv_extend' hAtlas hq
    rw [hRange, mfderivWithin_univ] at hLeft hRight
    have hInv := ContinuousLinearMap.inverse_eq hLeft hRight
    have hBack : g (f q) = q := by
      rw [hArg]
      exact C.left_inv hCSource
    change (⟨q, (mfderiv I I f q).inverse v⟩ : TangentBundle I normalizationComplexPoints) =
      ⟨g (f q), mfderiv I I g (f q) v⟩
    rw [hDer, hInv]
    rw [← hArg]
    exact congrArg (fun q' : normalizationComplexPoints =>
      (⟨q', mfderiv I I g (f q) v⟩ : TangentBundle I normalizationComplexPoints)) hBack.symm
  have hCoordCont : ContinuousAt f p.1 := by
    have hChart : ContinuousAt A.chart p.1 :=
      A.chart.continuousOn.continuousAt (A.chart.open_source.mem_nhds hA)
    refine hChart.congr ?_
    filter_upwards [A.chart.open_source.eventually_mem hA] with q hq
    exact (hCoord q hq).symm
  let liftCoordinates (q : normalizationComplexPoints × V) := T.symm (f q.1, q.2)
  have hModelCont : ContinuousAt liftCoordinates p :=
    T.symm.continuous.continuousAt.comp
      ((hCoordCont.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
  have hAt : f p.1 ∈ A.chart.target := by
    change normalizationProjectionInVertex i p.1 ∈ A.chart.target
    rw [hCoord p.1 hA]
    exact A.chart.map_source hA
  have hG : ContMDiffAt I I ω g (f p.1) :=
    contMDiffAt_symm_of_mem_maximalAtlas A.mem_maximalAtlas hAt
  have hT : ContinuousAt (tangentMap I I g) (liftCoordinates p) :=
    hG.continuousAt_tangentMap (by simp)
  have hContinuity : ContinuousAt (tangentMap I I g ∘ liftCoordinates) p :=
    hT.comp hModelCont
  have hNear : tangentMap I I g ∘ liftCoordinates =ᶠ[𝓝 p] normalizationProjectionInVertex_inverseTangent i := by
    filter_upwards [continuous_fst.continuousAt.eventually (A.chart.open_source.eventually_mem hA)] with q hq
    exact (hLocal q.1 hq q.2).symm
  exact (hContinuity.congr hNear).continuousWithinAt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each real or complex coordinate axis yields a continuous tangent
vector field along either affine parametrization. -/
theorem normalizationExceptionalWall_affineFrame_continuous (e : Fin 2) (v : V) :
    letI := normalizationComplexAnalyticChartedSpace
    letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
    Continuous (fun z : ℂ => normalizationProjectionInVertex_inverseTangent (wallChart 0 e)
      (normalizationExceptionalWallAffineLift e z, v)) := by
  letI := normalizationComplexAnalyticChartedSpace
  letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
  apply (normalizationProjectionInVertex_inverseTangent_continuousOn (wallChart 0 e)).comp_continuous
    ((normalizationExceptionalWallAffineLift e).continuous.prodMk continuous_const)
  intro z
  refine ⟨⟨normalizationExceptionalWallAffineLift_unramified e z, ?_⟩, mem_univ _⟩
  rw [toricComplexVertexChart_source, normalizationExceptionalWallAffineLift_projection]
  exact mem_range_self _

end

end Uniruledness.AbelianCover
