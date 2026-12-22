import Uniruledness.AbelianCover.NormalizationFermatNativeKahlerMetric
import Uniruledness.AbelianCover.NormalizationFermatKahlerNativeScalar
import Uniruledness.AbelianCover.KahlerMetricHermitianCoordinateForm
import Uniruledness.AbelianCover.NormalizationFermatNativePSC
import Uniruledness.AbelianCover.CoordinateMetricGerms

/-!
# Negative scalar curvature for the native metric of every product Kähler form
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousAlternatingMap Filter Matrix Set
open scoped BigOperators ComplexOrder ContDiff Manifold Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev E (m : ℕ) := V × W m
private abbrev X (m : ℕ) := Z × T m
private abbrev P (m : ℕ) := Fin 3 ⊕ Fin m
private abbrev R (m : ℕ) := P m × Fin 2

local instance nativeKahlerObstructionCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance nativeKahlerObstructionSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold
local instance nativeKahlerObstructionPowerCharts (m : ℕ) : ChartedSpace (W m) (T m) := fermatPowerChartedSpace m
local instance nativeKahlerObstructionPowerSmooth (m : ℕ) : IsManifold 𝓘(ℝ,W m) ω (T m) := fermatPower_isManifold m ℝ
local instance nativeKahlerObstructionProductCharts (m : ℕ) : ChartedSpace (E m) (X m) := productSelfChartedSpace
local instance nativeKahlerObstructionProductSmooth (m : ℕ) : IsManifold 𝓘(ℝ,E m) ω (X m) := productSelf_isManifold

private abbrev c (p : Z) := chartAt V p
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev A {M Y J : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (d : J → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((d i).symm.trans (d j)) x
private abbrev model (m : ℕ) : (P m → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m
private abbrev preferIndex {m : ℕ} {F : FermatPowerConvexAtlas m} (i : Z × F.points) : X m := (i.1,i.2)

/-- The real coordinate basis of a Hermitian metric on the product. -/
def normalizationFermatKahlerCoordinateBasis (m : ℕ) (D : (R m → ℝ) ≃L[ℝ] (P m → ℂ)) :
    (R m → ℝ) ≃L[ℝ] E m :=
  D.trans (productHermitianCoordinateEquiv ℝ 3 m)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native metric constructed from a Kähler form has exactly the
coordinate matrices used in the Kähler scalar-curvature calculation. -/
private theorem exists_nativeKahlerCoordinateMetric_of_pairing {m : ℕ} (F : FermatPowerConvexAtlas m)
    (η : closedChartTwoForms (C F) (A (C F)))
    (hJ : η ∈ realOneOneChartForms (C F) (A (C F)))
    (hP : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (η.val i x))
    (D : (R m → ℝ) ≃L[ℝ] (P m → ℂ))
    (H : (Z × F.points) → E m → Matrix (P m) (P m) ℂ)
    (hPair : ∀ i x, x ∈ (C F i).target → ∀ u v : P m → ℂ,
      kahlerMetricBilinearFormMap (η.val i x) (model m u) (model m v) = hermitianRealPair (H i x) u v) :
    ∃ G : NormalizationFermatSmoothRiemannianMetric m,
      ∀ i y, normalizationFermatKahlerCoordinateBasis m D y ∈ (C F i).target →
        riemannianMetricCoordinateMatrix G (preferIndex i) (normalizationFermatKahlerCoordinateBasis m D) y =
          kahlerRealCoordinateMetric D (H i ∘ model m) y := by
  obtain ⟨G,hG⟩ := normalizationFermat_exists_nativeKahlerMetric F η hJ hP
  refine ⟨G,?_⟩
  intro i y hy
  ext a b
  rw [riemannianMetricCoordinateMatrix_apply]
  change tangentMetricChartForm G (preferIndex i) ((chartAt (E m) (preferIndex i)).symm (model m (D y)))
    (model m (D (Pi.single a 1))) (model m (D (Pi.single b 1))) =
      hermitianRealPair (H i (model m (D y)))
        (D (Pi.single a 1)) (D (Pi.single b 1))
  rw [hG i (model m (D y)) hy]
  exact hPair i (model m (D y)) hy _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine smooth metric determined by every product Kähler form
has strictly negative native scalar curvature at a point of a preferred
chart of the same manifold carrying the PSC metric. -/
private theorem nativeKahlerMetric_negative_of_scalarPoint {m : ℕ} (F : FermatPowerConvexAtlas m)
    (η : closedChartTwoForms (C F) (A (C F)))
    (hJ : η ∈ realOneOneChartForms (C F) (A (C F)))
    (hP : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (η.val i x))
    (D : (R m → ℝ) ≃L[ℝ] (P m → ℂ))
    (H : (Z × F.points) → E m → Matrix (P m) (P m) ℂ)
    (hPair : ∀ i x, x ∈ (C F i).target → ∀ u v : P m → ℂ,
      kahlerMetricBilinearFormMap (η.val i x) (model m u) (model m v) = hermitianRealPair (H i x) u v)
    (hExists : ∃ (i : Z × F.points) (x : E m), x ∈ (C F i).target ∧
        let g := kahlerRealCoordinateMetric D (H i ∘ model m)
        coordinateScalarCurvature g (coordinateChristoffel g) (D.symm ((model m).symm x)) < 0) :
    ∃ G : NormalizationFermatSmoothRiemannianMetric m,
      (∀ i y, normalizationFermatKahlerCoordinateBasis m D y ∈ (C F i).target →
        riemannianMetricCoordinateMatrix G (preferIndex i) (normalizationFermatKahlerCoordinateBasis m D) y =
          kahlerRealCoordinateMetric D (H i ∘ model m) y) ∧
      ∃ p : X m, ∃ y : R m → ℝ,
        normalizationFermatKahlerCoordinateBasis m D y ∈ (chartAt (E m) p).target ∧
        let g := riemannianMetricCoordinateMatrix G p (normalizationFermatKahlerCoordinateBasis m D)
        coordinateScalarCurvature g (coordinateChristoffel g) y < 0 := by
  obtain ⟨G,hMetric⟩ := exists_nativeKahlerCoordinateMetric_of_pairing F η hJ hP D H hPair
  obtain ⟨i,x,hx,hNeg⟩ := hExists
  let p := preferIndex i
  let e := normalizationFermatKahlerCoordinateBasis m D
  let y := D.symm ((model m).symm x)
  have he : e y = x := by
    change model m (D (D.symm ((model m).symm x))) = x
    rw [D.apply_symm_apply,(model m).apply_symm_apply]
  have hy : e y ∈ (C F i).target := he.symm ▸ hx
  have hNear : ∀ᶠ w in 𝓝 y, e w ∈ (C F i).target :=
    e.continuous.continuousAt.eventually ((C F i).open_target.eventually_mem hy)
  have hGerm := hNear.mono fun w hw => hMetric i w hw
  have hEq := coordinateScalarCurvature_metric_congr hGerm
  obtain ⟨r,hr⟩ := F.nativeBall i.2
  have hNative : e y ∈ (chartAt (E m) p).target := by
    rw [he]
    have hxF := hx.2
    rw [hr] at hxF
    exact ⟨hx.1,hxF.2⟩
  exact ⟨G,hMetric,p,y,hNative,lt_of_eq_of_lt hEq hNeg⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native metric constructed from a Kähler form has exactly the
coordinate matrices used in the Kähler scalar-curvature calculation. -/
theorem normalizationFermat_exists_nativeKahlerCoordinateMetric {m : ℕ} (F : FermatPowerConvexAtlas m)
    (η : closedChartTwoForms (C F) (A (C F)))
    (hJ : η ∈ realOneOneChartForms (C F) (A (C F)))
    (hP : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (η.val i x))
    (D : (R m → ℝ) ≃L[ℝ] (P m → ℂ)) :
    ∃ G : NormalizationFermatSmoothRiemannianMetric m,
      ∀ i y, normalizationFermatKahlerCoordinateBasis m D y ∈ (C F i).target →
        riemannianMetricCoordinateMatrix G (preferIndex i) (normalizationFermatKahlerCoordinateBasis m D) y =
          kahlerRealCoordinateMetric D (atlasKahlerHermitianMatrix (model m) η i ∘ model m) y :=
  exists_nativeKahlerCoordinateMetric_of_pairing F η hJ hP D (atlasKahlerHermitianMatrix (model m) η)
    (fun i x hx u v => atlasKahlerMetricBilinearForm_eq_hermitianRealPair (model m) η hJ i x hx u v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine smooth metric determined by every product Kähler form
has strictly negative native scalar curvature at a point of a preferred
chart of the same manifold carrying the PSC metric. -/
theorem normalizationFermat_nativeKahlerMetric_negativeScalarPoint {m : ℕ} (F : FermatPowerConvexAtlas m)
    (η : closedChartTwoForms (C F) (A (C F)))
    (hJ : η ∈ realOneOneChartForms (C F) (A (C F)))
    (hP : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (η.val i x))
    (D : (R m → ℝ) ≃L[ℝ] (P m → ℂ)) :
    ∃ G : NormalizationFermatSmoothRiemannianMetric m,
      (∀ i y, normalizationFermatKahlerCoordinateBasis m D y ∈ (C F i).target →
        riemannianMetricCoordinateMatrix G (preferIndex i) (normalizationFermatKahlerCoordinateBasis m D) y =
          kahlerRealCoordinateMetric D (atlasKahlerHermitianMatrix (model m) η i ∘ model m) y) ∧
      ∃ p : X m, ∃ y : R m → ℝ,
        normalizationFermatKahlerCoordinateBasis m D y ∈ (chartAt (E m) p).target ∧
        let g := riemannianMetricCoordinateMatrix G p (normalizationFermatKahlerCoordinateBasis m D)
        coordinateScalarCurvature g (coordinateChristoffel g) y < 0 :=
  nativeKahlerMetric_negative_of_scalarPoint F η hJ hP D (atlasKahlerHermitianMatrix (model m) η)
    (fun i x hx u v => atlasKahlerMetricBilinearForm_eq_hermitianRealPair (model m) η hJ i x hx u v)
    (normalizationFermatExample_kahlerNativeScalar_exists_negative_point F η hJ hP D)

end

end Uniruledness.AbelianCover
