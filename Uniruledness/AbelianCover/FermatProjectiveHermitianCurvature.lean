import Uniruledness.AbelianCover.FermatCurveDeRhamIntegral
import Uniruledness.AbelianCover.FermatTranslationHomogeneousCoordinates
import Uniruledness.AbelianCover.ToricProjectiveCurvatureCoordinates

/-!
# The projective metric in the Fermat translation atlas
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V := Fin 3 → ℂ
private abbrev X := Fin 2 → ℂ

/-- The homogeneous squared norm of the three projective coordinates. -/
def fermatHomogeneousNormSq (v : V) : ℝ :=
  ∑ j, Complex.normSq (v j)

theorem fermatHomogeneousNormSq_pos {v : V} (hv : v ≠ 0) : 0 < fermatHomogeneousNormSq v := by
  have hn : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hn
  exact (Complex.normSq_pos.mpr hj).trans_le (Finset.single_le_sum
    (fun k _ => Complex.normSq_nonneg (v k)) (Finset.mem_univ j))

theorem fermatHomogeneousNormSq_smul (k : ℂ) (v : V) :
    fermatHomogeneousNormSq (k • v) = Complex.normSq k * fermatHomogeneousNormSq v := by
  simp only [fermatHomogeneousNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
theorem fermatHomogeneousNormSq_contDiff : ContDiff ℝ ∞ fermatHomogeneousNormSq := by
  have hNorm (j : Fin 3) : ContDiff ℝ ∞ (fun w : V => Complex.normSq (w j)) := by
    let L := (ContinuousLinearMap.proj j : V →L[ℂ] ℂ).restrictScalars ℝ
    have hR := (Complex.reCLM.comp L).contDiff (n := ∞)
    have hI := (Complex.imCLM.comp L).contDiff (n := ∞)
    exact (hR.mul hR).add (hI.mul hI)
  have h : fermatHomogeneousNormSq = fun x : V =>
      Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2) := by
    funext x
    rw [fermatHomogeneousNormSq, Fin.sum_univ_three]
  rw [h]
  exact ((hNorm 0).add (hNorm 1)).add (hNorm 2)

namespace FermatCurveIntegrationAtlas

variable (F : FermatCurveIntegrationAtlas)

private abbrev A := holomorphicAtlasDerivative F.chart

/-- The inverse squared projective norm in the chosen Fermat chart. -/
def projectiveDensity (i : F.indices) (x : ℂ) : ℝ :=
  (fermatHomogeneousNormSq
    (fermatNormalizedRepresentative (F.analysisChart i).index ((F.chart i).symm x)))⁻¹

private theorem normalization_ne_zero (i : F.indices) (x : ℂ) (hx : x ∈ (F.chart i).target) :
    fermatNormalizedRepresentative (F.analysisChart i).index ((F.chart i).symm x) ≠ 0 := by
  have h := fermatNormalizedRepresentative_pivot (F.analysisChart i).index ((F.chart i).symm x)
    ((F.analysisChart i).representative_pivot_ne_zero _ ((F.chart i).map_target hx))
  intro h0
  exact one_ne_zero (h.symm.trans (congrFun h0 _))

theorem projectiveDensity_pos (i : F.indices) (x : ℂ) (hx : x ∈ (F.chart i).target) :
    0 < F.projectiveDensity i x :=
  inv_pos.mpr (fermatHomogeneousNormSq_pos (F.normalization_ne_zero i x hx))

private theorem projectiveDensity_smooth (i : F.indices) :
    ContDiffOn ℝ ∞ (F.projectiveDensity i) (F.chart i).target := by
  intro x hx
  have hChart := ((F.analysisChart i).normalizedRepresentative_analyticAt x hx).1
  have hR : ContDiffAt ℝ ∞ (fermatNormalizedRepresentative (F.analysisChart i).index ∘ (F.chart i).symm) x :=
    (hChart.contDiffAt : ContDiffAt ℂ ∞ _ _).restrict_scalars ℝ
  exact ((fermatHomogeneousNormSq_contDiff.contDiffAt.comp x hR).inv
    (fermatHomogeneousNormSq_pos (F.normalization_ne_zero i x hx)).ne').contDiffWithinAt

def projectiveTransition (i j : F.indices) (x : ℂ) : ℂ :=
  (fermatNormalizedRepresentative (F.analysisChart i).index ((F.chart i).symm x)
    (F.analysisChart j).index)⁻¹

private theorem projectiveTransition_analyticAt_ne_zero (i j : F.indices) (x : ℂ)
    (hx : x ∈ ((F.chart i).symm.trans (F.chart j)).source) :
    AnalyticAt ℂ (F.projectiveTransition i j) x ∧ F.projectiveTransition i j x ≠ 0 := by
  let q := (F.chart i).symm x
  let a := (F.analysisChart i).index
  let b := (F.analysisChart j).index
  have ha := (F.analysisChart i).representative_pivot_ne_zero q ((F.chart i).map_target hx.1)
  have hb := (F.analysisChart j).representative_pivot_ne_zero q hx.2
  have hNZ : fermatNormalizedRepresentative a q b ≠ 0 := div_ne_zero hb ha
  have hC := ((F.analysisChart i).normalizedRepresentative_analyticAt x hx.1).1
  have hB : AnalyticAt ℂ (fun w => fermatNormalizedRepresentative a ((F.chart i).symm w) b) x :=
    AnalyticAt.comp (f := fermatNormalizedRepresentative a ∘ (F.chart i).symm)
      (g := (ContinuousLinearMap.proj b : V →L[ℂ] ℂ))
      ((ContinuousLinearMap.proj b : V →L[ℂ] ℂ).analyticAt (fermatNormalizedRepresentative a q)) hC
  exact ⟨hB.inv hNZ, inv_ne_zero hNZ⟩

/-- The standard dual tautological metric expressed in the translation charts. -/
def projectiveMetric : ChartHermitianLineMetric F.chart F.projectiveTransition where
  density := F.projectiveDensity
  smooth := F.projectiveDensity_smooth
  positive := F.projectiveDensity_pos
  transition i j q hi hj := by
    let a := (F.analysisChart i).index
    let b := (F.analysisChart j).index
    have ha : q.val.rep a ≠ 0 := (F.analysisChart i).representative_pivot_ne_zero q hi
    have hb : q.val.rep b ≠ 0 := (F.analysisChart j).representative_pivot_ne_zero q hj
    have hR : fermatNormalizedRepresentative a q =
        (fermatNormalizedRepresentative a q b) • fermatNormalizedRepresentative b q := by
      funext k
      change q.val.rep k / q.val.rep a =
        (q.val.rep b / q.val.rep a) * (q.val.rep k / q.val.rep b)
      field_simp [ha, hb]
    unfold projectiveDensity projectiveTransition
    rw [(F.chart i).left_inv hi, (F.chart j).left_inv hj]
    change (fermatHomogeneousNormSq (fermatNormalizedRepresentative a q))⁻¹ =
      (fermatHomogeneousNormSq (fermatNormalizedRepresentative b q))⁻¹ *
        Complex.normSq (fermatNormalizedRepresentative a q b)⁻¹
    conv_lhs => rw [hR, fermatHomogeneousNormSq_smul]
    rw [Complex.normSq_inv, mul_inv_rev]

/-- The real curvature in the projective line of the Fermat embedding. -/
def projectiveCurvature : closedChartTwoForms F.chart (A F) :=
  chartHermitianLineMetricCurvature F.chart (A F) F.projectiveTransition F.transition_analyticAt
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (F.projectiveTransition_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (F.projectiveTransition_analyticAt_ne_zero i j x hx).2) F.projectiveMetric

def projectiveCurvatureClass : AtlasDeRhamTwo F.chart (A F) :=
  Submodule.Quotient.mk F.projectiveCurvature

private def forgetPivot (i : Fin 3) : V →L[ℂ] X :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (i + 1), ContinuousLinearMap.proj (i + 2)]

private theorem normSq_of_pivot_eq_one (i : Fin 3) (v : V) (hi : v i = 1) :
    fermatHomogeneousNormSq v = toricRayZeroProjectiveNormSq (forgetPivot i v) := by
  rw [fermatHomogeneousNormSq, Fin.sum_univ_three, toricRayZeroProjectiveNormSq]
  fin_cases i
  · change v 0 = 1 at hi
    change _ = 1 + Complex.normSq (v 1) + Complex.normSq (v 2)
    rw [hi, map_one]
  · change v 1 = 1 at hi
    change _ = 1 + Complex.normSq (v 2) + Complex.normSq (v 0)
    rw [hi, map_one]
    ring
  · change v 2 = 1 at hi
    change _ = 1 + Complex.normSq (v 0) + Complex.normSq (v 1)
    rw [hi, map_one]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- The raw real curvature of the projective line has negative area
density in every Fermat chart. -/
theorem projectiveCurvature_area_neg (i : F.indices) (x : ℂ) (hx : x ∈ (F.chart i).target) :
    F.projectiveCurvature.val i x Complex.basisOneI < 0 := by
  let C := F.analysisChart i
  let R := fermatNormalizedRepresentative C.index ∘ (F.chart i).symm
  let T : ℂ → X := forgetPivot C.index ∘ R
  have hR := C.normalizedRepresentative_analyticAt x hx
  have hT : AnalyticAt ℂ T x := ((forgetPivot C.index).analyticAt (R x)).comp hR.1
  let m (y : X) := (toricRayZeroProjectiveNormSq y)⁻¹
  have hNear : F.projectiveDensity i =ᶠ[𝓝 x] fun w => m (T w) * Complex.normSq (1 : ℂ) := by
    filter_upwards [(F.chart i).open_target.eventually_mem hx] with w hw
    have hPivot := C.representative_pivot_ne_zero ((F.chart i).symm w) ((F.chart i).map_target hw)
    have hOne := fermatNormalizedRepresentative_pivot C.index _ hPivot
    change (fermatHomogeneousNormSq (R w))⁻¹ = m (T w) * Complex.normSq (1 : ℂ)
    rw [map_one, mul_one, normSq_of_pivot_eq_one C.index (R w) hOne]
    rfl
  have hM : ContDiffAt ℝ 2 m (T x) := (toricRayZeroProjectiveNormSq_smooth.contDiffAt.inv
    (toricRayZeroProjectiveNormSq_pos (T x)).ne').of_le (by simp)
  have hPull := hermitianLineCurvature_pullback hT hM (inv_pos.mpr (toricRayZeroProjectiveNormSq_pos (T x)))
    (analyticAt_const (v := (1 : ℂ))) one_ne_zero hNear
  have hD : fderiv ℂ T x 1 ≠ 0 := by
    intro h0
    let u : X →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have hFirst : (fun w => fermatNormalizedRepresentative C.index ((F.chart i).symm w) (C.index + 1)) =
        u ∘ T := by funext w; rfl
    apply hR.2
    rw [hFirst, ← fderiv_apply_one_eq_deriv, fderiv_comp x u.differentiableAt hT.differentiableAt,
      ContinuousLinearMap.comp_apply, h0, map_zero]
  change hermitianLineCurvature (F.projectiveDensity i) x Complex.basisOneI < 0
  rw [hPull, hT.differentiableAt.fderiv_restrictScalars ℝ, Complex.coe_basisOneI]
  let L := fderiv ℂ T x
  have hVec : (fun k : Fin 2 => L (![1, Complex.I] k)) = ![L 1, Complex.I • L 1] := by
    funext k
    fin_cases k
    · rfl
    · change L Complex.I = Complex.I • L 1
      rw [← L.map_smul, smul_eq_mul, mul_one]
  change hermitianLineCurvature m (T x) (fun k : Fin 2 => L (![1, Complex.I] k)) < 0
  rw [hVec]
  exact toricRayZeroProjectiveCurvature_apply_complexLine_neg (T x) (L 1) hD

/-- The standard projective curvature class of the Fermat embedding has negative period. -/
theorem projectiveCurvature_integral_neg : F.integral F.projectiveCurvatureClass < 0 := by
  have h := F.integral_pos_of_positive (-F.projectiveCurvature) (fun i x hx => by
    change 0 < -F.projectiveCurvature.val i x Complex.basisOneI
    exact neg_pos.mpr (F.projectiveCurvature_area_neg i x hx))
  change 0 < F.integral (-F.projectiveCurvatureClass) at h
  rwa [F.integral.map_neg, neg_pos] at h

end FermatCurveIntegrationAtlas

end

end Uniruledness.AbelianCover
