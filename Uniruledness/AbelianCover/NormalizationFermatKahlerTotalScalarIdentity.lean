import Uniruledness.AbelianCover.NormalizationFermatKahlerObstruction

/-!
# The total Riemannian scalar curvature and the canonical intersection
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev E (m : ℕ) := V × W m
private abbrev P (m : ℕ) := Fin 3 ⊕ Fin m

local instance totalScalarCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (p : Z) := chartAt V p
private abbrev A {M Y I : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : I → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev model (m : ℕ) : (P m → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m

/-- The integral of the real scalar curvature, without the factor one
half appearing in the normalized wedge density. -/
def normalizationFermatTotalScalarCurvature {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ) (form : closedChartTwoForms (C F) (A (C F)))
    (S : (Z × F.points) → E m → ℝ) : ℝ :=
  2 * normalizationFermatProductScalarIntegral F t w form S

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For any Kähler scalar function satisfying the pointwise Ricci wedge
identity, its total scalar curvature equals the canonical intersection
with the usual dimensional and Chern-curvature normalization. -/
theorem normalizationFermatTotalScalarCurvature_eq_canonicalIntersection {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target)
    (S : (Z × F.points) → E m → ℝ)
    (hS : ∀ i x, x ∈ (C F i).target → (2 + m + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix (model m) form i) x)
      (coordinateTwoFormPower (form.val i x) (2 + m)) =
      (S i x / 2) • coordinateTwoFormPower (form.val i x) (2 + m + 1)) :
    normalizationFermatTotalScalarCurvature F t w form S =
      -(4 * Real.pi) / ((2 + m).factorial : ℝ) * normalizationFermatCanonicalIntersection F t w form := by
  let k := 2 + m
  let b := normalizationFermatProductIntegrationBasis m
  let μ := (volume : Measure V).prod (volume : Measure (W m))
  let s (i : t × F.points) : Z × F.points := (i.1, i.2)
  let e := C F ∘ s
  let p := productChartWeight w F.partition.weight
  let H := atlasKahlerHermitianMatrix (model m) form
  let f := normalizationFermatProductCanonicalFrameFactor F
  let g := atlasKahlerCanonicalMetric (model m) form hJ hPos f
    (normalizationFermatProductCanonicalFrameFactor_eq_inv_det F)
  let D := normalizationFermatProductCanonicalMetricCurvature F g
  have hD (i : Z × F.points) (x : E m) (hx : x ∈ (C F i).target) :
      D.val i x = -hermitianLogDeterminantCurvature (H i) x :=
    atlasKahlerCanonicalMetric_curvature_eq_neg (model m) form hJ hPos f
      (normalizationFermatProductCanonicalFrameFactor_eq_inv_det F) i x hx
  have hPair : normalizationFermatProductCurvatureIntegral F t w D form =
      normalizationFermatProductCanonicalIntegral F t w form :=
    normalizationFermatProductCurvatureIntegral_eq_of_classes_eq F t w hwOne hwSupp hwSmooth _ _ _ _
      (normalizationFermatProductCanonicalMetricCurvature_class_eq F g) rfl
  let B (i : t × F.points) (x : E m) := coordinateTwoFormPower (form.val (s i) x) k
  let L (i : t × F.points) (x : E m) := coordinateWedgeTwoLinearLeft (B i x)
  have hDet : normalizationFermatProductScalarIntegral F t w form S =
      (-1 / (2 * (k.factorial : ℝ))) * ∑ i : t × F.points, ∫ x in (e i).target,
        p i ((e i).symm x) * L i x (hermitianLogDeterminantCurvature (H (s i)) x) b ∂μ :=
    finiteAtlasKahlerScalarIntegral_eq_determinantCurvaturePairing k b e p (H ∘ s)
      (form.val ∘ s) (S ∘ s) μ (fun i x hx => hS (s i) x hx)
  have hSum : (∑ i : t × F.points, ∫ x in (e i).target,
        p i ((e i).symm x) * L i x (hermitianLogDeterminantCurvature (H (s i)) x) b ∂μ) =
      -normalizationFermatProductCurvatureIntegral F t w D form := by
    unfold normalizationFermatProductCurvatureIntegral atlasCurvaturePowerIntegral
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_neg]
    apply setIntegral_congr_fun (e i).open_target.measurableSet
    intro x hx
    change _ = -(p i ((e i).symm x) * L i x (D.val (s i) x) b)
    rw [hD (s i) x hx, map_neg, ContinuousAlternatingMap.neg_apply, mul_neg, neg_neg]
  unfold normalizationFermatTotalScalarCurvature normalizationFermatCanonicalIntersection
  rw [hDet, hSum, hPair]
  have hPi : 4 * Real.pi ≠ 0 := by positivity
  have hFact : (k.factorial : ℝ) ≠ 0 := by positivity
  have hNumeric (a : ℝ) : 2 * ((-1 / (2 * (k.factorial : ℝ))) * (-a)) =
      -(4 * Real.pi) / (k.factorial : ℝ) * (-a / (4 * Real.pi)) := by
    field_simp [hPi,hFact] <;> ring
  exact hNumeric _

/-- In particular the scalar curvature integral of every actual Kähler
metric is strictly negative, independently of the choice of scalar
coefficient satisfying the Ricci wedge formula. -/
theorem normalizationFermatTotalScalarCurvature_neg {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : T m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target)
    (S : (Z × F.points) → E m → ℝ)
    (hS : ∀ i x, x ∈ (C F i).target → (2 + m + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix (model m) form i) x)
      (coordinateTwoFormPower (form.val i x) (2 + m)) =
      (S i x / 2) • coordinateTwoFormPower (form.val i x) (2 + m + 1)) :
    normalizationFermatTotalScalarCurvature F t w form S < 0 := by
  rw [normalizationFermatTotalScalarCurvature_eq_canonicalIntersection F form hJ hPos t w hwOne hwSupp hwSmooth S hS]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity))
    (normalizationFermatCanonicalIntersection_pos F o q form ⟨form,hJ,hPos,rfl⟩ t w hwOne hwSupp hwSmooth)

end

end Uniruledness.AbelianCover
