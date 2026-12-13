import Uniruledness.AbelianCover.NormalizationFermatProductKahlerSplitting
import Uniruledness.AbelianCover.NormalizationCanonicalCubeDeRhamClass

/-!
# Canonical curvature on the normalization times a Fermat power
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff LinearAlgebra.Projectivization Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ

local instance canonicalProduct_projectivizationT2Space : T2Space (ℙ ℂ (Fin 3 → ℂ)) :=
  Uniruledness.AppendixA.complexProjectivization_t2Space (Fin 3)

local instance canonicalProduct_normalizationChartedSpace : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i

private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart

private abbrev transition {M E I : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (d : I → OpenPartialHomeomorph M E) (i j : I) := (d i).symm.trans (d j)

set_option backward.isDefEq.respectTransparency false in
/-- The complex Jacobian determinant of a product chart change is the
Jacobian determinant of the threefold chart change. -/
theorem normalizationFermatProduct_transition_det {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i j : Z × F.points) (x : V × W m) (hx : x ∈ (transition (C F) i j).source) :
    ((fderiv ℂ (transition (C F) i j) x).toLinearMap).det =
      (complexChartTransitionMatrix (transition c i.1 j.1) x.1).det := by
  have hX : x.1 ∈ (transition c i.1 j.1).source := ⟨hx.1.1, hx.2.1⟩
  have hY : x.2 ∈ (transition F.chart i.2 j.2).source := ⟨hx.1.2, hx.2.2⟩
  let L := fderiv ℂ (transition c i.1 j.1) x.1
  let R := fderiv ℂ (transition F.chart i.2 j.2) x.2
  have hL : HasFDerivAt (transition c i.1 j.1) L x.1 :=
    (normalizationComplexPoints_chartTransition_analyticAt _ _ _ hX).differentiableAt.hasFDerivAt
  have hR : HasFDerivAt (transition F.chart i.2 j.2) R x.2 :=
    (F.analyticTransition _ _ _ hY).differentiableAt.hasFDerivAt
  have hD : HasFDerivAt (transition (C F) i j) (L.prodMap R) x :=
    (hL.comp x (ContinuousLinearMap.fst ℂ V (W m)).hasFDerivAt).prodMk
      (hR.comp x (ContinuousLinearMap.snd ℂ V (W m)).hasFDerivAt)
  rw [hD.fderiv, show R = ContinuousLinearMap.id ℂ (W m) from F.derivative_transition _ _ _ hY]
  change (LinearMap.prodMap L.toLinearMap (LinearMap.id : W m →ₗ[ℂ] W m)).det = L.toLinearMap.toMatrix'.det
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_toMatrix']

/-- The canonical line frame factor on the product, expressed using
the translation trivialization of the Fermat canonical line. -/
def normalizationFermatProductCanonicalFrameFactor {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i j : Z × F.points) (x : V × W m) : ℂ :=
  normalizationCanonicalLineFrameFactor i.1 j.1 x.1

/-- The frame factor is the inverse determinant of the full product transition. -/
theorem normalizationFermatProductCanonicalFrameFactor_eq_inv_det {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i j : Z × F.points) (x : V × W m) (hx : x ∈ (transition (C F) i j).source) :
    normalizationFermatProductCanonicalFrameFactor F i j x =
      ((fderiv ℂ (transition (C F) i j) x).toLinearMap.det)⁻¹ := by
  rw [normalizationFermatProduct_transition_det F i j x hx]
  rfl

private theorem normalizationFermatProduct_frameFactor_det_ne_zero {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i j : Z × F.points) (x : V × W m) (hx : x ∈ (transition (C F) i j).source) :
    (complexChartTransitionMatrix (transition c i.1 j.1) x.1).det ≠ 0 := by
  let T := transition c i.1 j.1
  have hT : x.1 ∈ T.source := ⟨hx.1.1, hx.2.1⟩
  exact complexChartTransitionMatrix_det_ne_zero T x.1 hT
    (normalizationComplexPoints_chartTransition_analyticAt _ _ _ hT).differentiableAt
    (normalizationComplexPoints_chartTransition_analyticAt _ _ _ (T.map_source hT)).differentiableAt

/-- A reference Hermitian metric on the product canonical line,
obtained by pulling back the threefold reference density. -/
def normalizationFermatProductCanonicalReferenceMetric {m : ℕ} (F : FermatPowerConvexAtlas m) :
    ChartHermitianLineMetric (C F) (normalizationFermatProductCanonicalFrameFactor F) where
  density i x := normalizationCanonicalLineReferenceMetric.density i.1 x.1
  smooth i := (normalizationCanonicalLineReferenceMetric.smooth i.1).comp contDiff_fst.contDiffOn
    (fun _ hx => hx.1)
  positive i x hx := normalizationCanonicalLineReferenceMetric.positive i.1 x.1 hx.1
  transition i j x hi hj := normalizationCanonicalLineReferenceMetric.transition i.1 j.1 x.1 hi.1 hj.1

private theorem normalizationFermatProduct_frameFactor_analyticAt {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i j : Z × F.points) (x : V × W m) (hx : x ∈ (transition (C F) i j).source) :
    AnalyticAt ℂ (normalizationFermatProductCanonicalFrameFactor F i j) x :=
  ((complexChartTransitionMatrix_det_analyticAt
    (normalizationComplexPoints_chartTransition_analyticAt i.1 j.1 x.1 ⟨hx.1.1, hx.2.1⟩)).inv
      (normalizationFermatProduct_frameFactor_det_ne_zero F i j x hx)).comp analyticAt_fst

private abbrev hT {m : ℕ} (F : FermatPowerConvexAtlas m) :=
  holomorphicProductCharts_transition_analyticAt c F.chart
    normalizationComplexPoints_chartTransition_analyticAt F.analyticTransition

/-- A Hermitian metric on the product canonical line supplies a
closed chart representative of its curvature. -/
def normalizationFermatProductCanonicalMetricCurvature {m : ℕ} (F : FermatPowerConvexAtlas m)
    (H : ChartHermitianLineMetric (C F) (normalizationFermatProductCanonicalFrameFactor F)) :
    closedChartTwoForms (C F) (fun i j x => fderiv ℂ (transition (C F) i j) x) :=
  chartHermitianLineMetricCurvature (C F) _ (normalizationFermatProductCanonicalFrameFactor F) (hT F)
    (fun i j x hx => (hT F i j x hx).differentiableAt.hasFDerivAt)
    (normalizationFermatProduct_frameFactor_analyticAt F)
    (fun i j x hx => inv_ne_zero (normalizationFermatProduct_frameFactor_det_ne_zero F i j x hx)) H

/-- The curvature representative of the canonical class on the product. -/
def normalizationFermatProductCanonicalCurvature {m : ℕ} (F : FermatPowerConvexAtlas m) :
    closedChartTwoForms (C F) (fun i j x => fderiv ℂ (transition (C F) i j) x) :=
  normalizationFermatProductCanonicalMetricCurvature F (normalizationFermatProductCanonicalReferenceMetric F)

/-- The canonical metric induced by any Kähler form has the same
curvature class as the fixed reference metric. -/
theorem normalizationFermatProductCanonicalMetricCurvature_class_eq {m : ℕ} (F : FermatPowerConvexAtlas m)
    (H : ChartHermitianLineMetric (C F) (normalizationFermatProductCanonicalFrameFactor F)) :
    (Submodule.Quotient.mk (normalizationFermatProductCanonicalMetricCurvature F H) :
      AtlasDeRhamTwo (C F) (fun i j x => fderiv ℂ (transition (C F) i j) x)) =
      Submodule.Quotient.mk (normalizationFermatProductCanonicalCurvature F) :=
  chartHermitianLineMetric_curvatureClass_eq (C F) _ (normalizationFermatProductCanonicalFrameFactor F) (hT F)
    (fun i j x hx => (hT F i j x hx).differentiableAt.hasFDerivAt)
    (normalizationFermatProduct_frameFactor_analyticAt F)
    (fun i j x hx => inv_ne_zero (normalizationFermatProduct_frameFactor_det_ne_zero F i j x hx))
    H (normalizationFermatProductCanonicalReferenceMetric F)

set_option backward.isDefEq.respectTransparency false in
/-- The product canonical curvature acts only on the threefold coordinates. -/
theorem normalizationFermatProductCanonicalCurvature_val {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i : Z × F.points) (x : V × W m) (hx : x ∈ (C F i).target) :
    (normalizationFermatProductCanonicalCurvature F).val i x =
      compContinuousLinearMap (hermitianLineCurvature (normalizationCanonicalLineReferenceMetric.density i.1) x.1)
        (ContinuousLinearMap.fst ℝ V (W m)) := by
  let w := normalizationCanonicalLineReferenceMetric
  change hermitianLineCurvature (w.density i.1 ∘ Prod.fst) x = _
  have hSmooth : ContDiffAt ℝ 2 (w.density i.1) x.1 :=
    ((w.smooth i.1).contDiffAt ((c i.1).open_target.mem_nhds hx.1)).of_le (by simp)
  have h := extDeriv_complexPotentialOneForm_comp_of_holomorphic
    (hSmooth.log (w.positive i.1 x.1 hx.1).ne') (analyticAt_fst (𝕜 := ℂ) (p := x))
  change _ = compContinuousLinearMap _ (fderiv ℝ (ContinuousLinearMap.fst ℝ V (W m)) x) at h
  rw [(ContinuousLinearMap.fst ℝ V (W m)).hasFDerivAt.fderiv] at h
  exact h

end

end Uniruledness.AbelianCover
