import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Uniruledness.AbelianCover.NormalizationRealManifold

/-!
# The real tangent bundle of the analytic normalization
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev N := normalizationComplexPoints
private abbrev CR := 𝓘(ℝ, V)
private abbrev CC := 𝓘(ℂ, V)

local instance : ChartedSpace V N := normalizationComplexAnalyticChartedSpace
local instance : IsManifold CR ω N := normalizationComplexPoints_isRealManifold
local instance : IsManifold CC ω N := normalizationComplexPoints_isManifold

set_option backward.isDefEq.respectTransparency false in
/-- In the same atlas, the real tangent transition is the underlying
real-linear map of the holomorphic tangent transition. -/
theorem normalizationTangentCoordChange_restrictScalars (x y p : N)
    (hx : p ∈ (chartAt V x).source) (hy : p ∈ (chartAt V y).source) :
    tangentCoordChange CR x y p = (tangentCoordChange CC x y p).restrictScalars ℝ := by
  let C := (normalizationComplexPoint_has_analyticChart x).choose
  let D := (normalizationComplexPoint_has_analyticChart y).choose
  have hTarget : C.chart p ∈ C.chart.target := C.chart.map_source hx
  have hOverlap : C.chart.symm (C.chart p) ∈ D.chart.source := by
    rwa [C.chart.left_inv hx]
  have hF := (C.transition_analyticAt D (C.chart p) hTarget hOverlap).differentiableAt.hasFDerivAt
  have hRealRange : range (CR : V → V) = univ := range_id
  have hComplexRange : range (CC : V → V) = univ := range_id
  rw [tangentCoordChange_def, tangentCoordChange_def, hRealRange, hComplexRange, fderivWithin_univ,
    fderivWithin_univ, extChartAt_coe, extChartAt_coe, extChartAt_coe_symm, extChartAt_coe_symm]
  exact (hF.restrictScalars ℝ).fderiv

private abbrev CT := TangentBundle CC N
private abbrev RT := TangentBundle CR N

private def tangentToReal (v : CT) : RT := ⟨v.proj, v.2⟩
private def tangentToComplex (v : RT) : CT := ⟨v.proj, v.2⟩

private theorem tangentTrivialization_restrictScalars (x : N) (v : CT)
    (hv : v.proj ∈ (chartAt V x).source) :
    trivializationAt V (TangentSpace CR) x (tangentToReal v) =
      trivializationAt V (TangentSpace CC) x v := by
  change (v.proj, tangentCoordChange CR v.proj x v.proj v.2) =
    (v.proj, tangentCoordChange CC v.proj x v.proj v.2)
  rw [normalizationTangentCoordChange_restrictScalars v.proj x v.proj (mem_chart_source V v.proj) hv]
  rfl

private theorem tangentToReal_continuous : Continuous tangentToReal := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (FiberBundle.continuousAt_totalSpace V (fun v : CT => v) (x₀ := p)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace V tangentToReal).mpr ⟨h.1, ?_⟩
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.eventually ((chartAt V p.proj).open_source.eventually_mem (mem_chart_source V p.proj))]
    with v hv
  exact congrArg Prod.snd (tangentTrivialization_restrictScalars p.proj v hv)

private theorem tangentToComplex_continuous : Continuous tangentToComplex := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (FiberBundle.continuousAt_totalSpace V (fun v : RT => v) (x₀ := p)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace V tangentToComplex).mpr ⟨h.1, ?_⟩
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.eventually ((chartAt V p.proj).open_source.eventually_mem (mem_chart_source V p.proj))]
    with v hv
  exact congrArg Prod.snd (tangentTrivialization_restrictScalars p.proj (tangentToComplex v) hv).symm

/-- The underlying real bundle of the holomorphic tangent bundle is
the tangent bundle of the real analytic normalization. -/
def normalizationRealTangentBundleHomeomorph : CT ≃ₜ RT where
  toFun := tangentToReal
  invFun := tangentToComplex
  left_inv v := by cases v; rfl
  right_inv v := by cases v; rfl
  continuous_toFun := tangentToReal_continuous
  continuous_invFun := tangentToComplex_continuous

@[simp]
theorem normalizationRealTangentBundleHomeomorph_apply (v : CT) :
    normalizationRealTangentBundleHomeomorph v = ⟨v.proj, v.2⟩ :=
  rfl

end

end Uniruledness.AbelianCover
