import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Uniruledness.AbelianCover.FermatProjectiveTranslationAtlas

/-!
# The Fermat translation manifold and its tangent transitions
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve

/-- Choose the preferred charts from the Fermat translation atlas. -/
def fermatTranslationChartedSpace : ChartedSpace ℂ E where
  atlas := range FermatProjectiveTranslationChart.chart
  chartAt p := (fermatProjectiveComplexCurve_has_translationChart p).choose.chart
  mem_chart_source p := (fermatProjectiveComplexCurve_has_translationChart p).choose_spec
  chart_mem_atlas _ := mem_range_self _

private theorem fermatTransition_translate (C D : FermatProjectiveTranslationChart) (z : ℂ)
    (hz : z ∈ (C.chart.symm.trans D.chart).source) :
    ∃ b : ℂ, (fun w => D.chart (C.chart.symm w)) =ᶠ[𝓝 z] fun w => w + b := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h := C.overlap_eventuallyEq_translation D (C.chart.symm z) (C.chart.map_target hz.1) hz.2
  rwa [C.chart.right_inv hz.1] at h

/-- Both the real and complex model structures of the translation
atlas are analytic. -/
theorem fermatTranslationChartedSpace_isManifold (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ] :
    letI := fermatTranslationChartedSpace
    IsManifold (𝓘(𝕜, ℂ)) ω E := by
  letI := fermatTranslationChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨C, rfl⟩ := he
  obtain ⟨D, rfl⟩ := hf
  intro z hz
  obtain ⟨b, hb⟩ := fermatTransition_translate C D z hz.1
  have hAdd : ContDiffAt 𝕜 ω (fun w : ℂ => w + b) z := contDiffAt_id.add contDiffAt_const
  exact (hAdd.congr_of_eventuallyEq hb).contDiffWithinAt

local instance : ChartedSpace ℂ E := fermatTranslationChartedSpace
local instance : IsManifold (𝓘(ℝ, ℂ)) ω E := fermatTranslationChartedSpace_isManifold ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The real tangent coordinate change is the identity on each overlap. -/
theorem fermatTangentCoordChange_eq_id (x y p : E)
    (hx : p ∈ (chartAt ℂ x).source) (hy : p ∈ (chartAt ℂ y).source) :
    tangentCoordChange (𝓘(ℝ, ℂ)) x y p = ContinuousLinearMap.id ℝ ℂ := by
  let C := (fermatProjectiveComplexCurve_has_translationChart x).choose
  let D := (fermatProjectiveComplexCurve_has_translationChart y).choose
  obtain ⟨b, hb⟩ := C.overlap_eventuallyEq_translation D p hx hy
  have hF : HasFDerivAt (fun w => D.chart (C.chart.symm w)) (ContinuousLinearMap.id ℝ ℂ) (C.chart p) :=
    ((hasFDerivAt_id (C.chart p)).add_const b).congr_of_eventuallyEq hb
  have hRange : range (𝓘(ℝ, ℂ) : ℂ → ℂ) = univ := range_id
  rw [tangentCoordChange_def, hRange, fderivWithin_univ, extChartAt_coe, extChartAt_coe_symm]
  exact hF.fderiv

/-- The real tangent trivialization is fiberwise the identity wherever
its underlying Fermat chart is defined. -/
theorem fermatTangentTrivialization_apply (x : E)
    (v : TangentBundle (𝓘(ℝ, ℂ)) E) (hv : v.proj ∈ (chartAt ℂ x).source) :
    trivializationAt ℂ (TangentSpace (𝓘(ℝ, ℂ))) x v = (v.proj, v.2) := by
  change (v.proj, tangentCoordChange (𝓘(ℝ, ℂ)) v.proj x v.proj v.2) = (v.proj, v.2)
  rw [fermatTangentCoordChange_eq_id v.proj x v.proj (mem_chart_source ℂ v.proj) hv]
  rfl

end

end Uniruledness.AbelianCover
