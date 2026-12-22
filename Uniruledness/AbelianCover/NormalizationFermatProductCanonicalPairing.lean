import Uniruledness.AbelianCover.NormalizationCanonicalLinePairingNegativity
import Uniruledness.AbelianCover.NormalizationFermatProductCanonicalCurvature
import Uniruledness.AbelianCover.ProductProjectionFormAssembly
import Uniruledness.AbelianCover.ProductChartIntegralFactorization
import Uniruledness.AbelianCover.ProductKahlerCurvatureDensity
import Uniruledness.AbelianCover.NormalizationFermatProductCurvatureIntegral

/-!
# The canonical pairing of the higher-dimensional Kähler classes
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev W (m : ℕ) := Fin m → ℂ

local instance fermatProductPairing_normalizationCharted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : I → OpenPartialHomeomorph X E) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- The canonical pairing with a split Kähler form is a positive
volume multiple of the threefold canonical pairing. -/
theorem normalizationFermatProductCanonicalIntegral_split_neg {m : ℕ} (F : FermatPowerConvexAtlas m)
    (q : T m) (η : closedChartTwoForms c (A c)) (ξ : closedChartTwoForms F.chart (A F.chart))
    (hη : η ∈ realOneOneChartForms c (A c)) (hξ : ξ ∈ realOneOneChartForms F.chart (A F.chart))
    (hpη : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x))
    (hpξ : ∀ j y, y ∈ (F.chart j).target → PositiveOnComplexLines (ξ.val j y))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    normalizationFermatProductCanonicalIntegral F t w
      (productClosedChartTwoFormAssembly normalizationComplexPoints_chartTransition_analyticAt
        F.analyticTransition (mem_chart_source V) F.mem_source η ξ) < 0 := by
  letI : Nonempty (T m) := ⟨q⟩
  let form := productClosedChartTwoFormAssembly normalizationComplexPoints_chartTransition_analyticAt
    F.analyticTransition (mem_chart_source V) F.mem_source η ξ
  let K (j : F.points) (y : W m) := hermitianMatrixFromKahlerForm (ξ.val j y)
  let H (i : Z) (x : V) := hermitianMatrixFromKahlerForm (η.val i x)
  let a := standardHermitianRealBasis (Equiv.refl (Fin 3))
  let b := normalizationFermatProductIntegrationBasis m
  let P := normalizationFermatProductCanonicalCurvature F
  let R := normalizationCanonicalLineCurvatureRepresentative
  let f (i : t) (x : V) := coordinateWedgeTwo (R.val i x) (coordinateTwoFormPower (η.val i x) 2) a
  let g (j : F.points) (y : W m) := (K j y).det.re
  let r : ℝ := ((2 + m).factorial : ℝ) / 2
  have hK (j : F.points) (y : W m) (hy : y ∈ (F.chart j).target) : (K j y).PosDef :=
    hermitianMatrixFromKahlerForm_posDef _ (hξ j y hy) (hpξ j y hy)
  have hPoint (i : t) (j : F.points) (z : V × W m)
      (hz : z ∈ (C F ((i : Z), j)).target) :
      coordinateWedgeTwo (P.val ((i : Z), j) z) (coordinateTwoFormPower (form.val ((i : Z), j) z) (2 + m)) b =
        (r * f i z.1) * g j z.2 := by
    have hH := hermitianMatrixFromKahlerForm_posDef (η.val i z.1) (hη i z.1 hz.1) (hpη i z.1 hz.1)
    have hA := productKahlerCurvatureDensity_factorization (H i z.1) (K j z.2)
      hH (hK j z.2 hz.2) (η.val i z.1) (R.val i z.1) (ξ.val j z.2)
      (hermitianMatrixFromKahlerForm_assoc _ (hη i z.1 hz.1))
      (hermitianMatrixFromKahlerForm_assoc _ (hξ j z.2 hz.2))
    have hΩ := productClosedChartTwoFormAssembly_val normalizationComplexPoints_chartTransition_analyticAt
      F.analyticTransition (mem_chart_source V) F.mem_source η ξ (i : Z) j z hz
    have hP := normalizationFermatProductCanonicalCurvature_val F ((i : Z), j) z hz
    change P.val ((i : Z), j) z =
      (R.val i z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ V (W m)) at hP
    rw [hΩ, hP]
    change _ / ((2 + m).factorial : ℝ) = f i z.1 / 2 * g j z.2 at hA
    calc
      _ = (f i z.1 / 2 * g j z.2) * ((2 + m).factorial : ℝ) :=
        (div_eq_iff (show ((2 + m).factorial : ℝ) ≠ 0 by positivity)).mp hA
      _ = _ := by dsimp only [r]; ring
  have hL : (∑ i : t, ∫ x in (c i).target, w i ((c i).symm x) * f i x) < 0 :=
    normalizationCanonicalLineCurvature_pairing_neg η hη hpη t w hwOne hwSupp hwSmooth
  have hR : 0 < ∑ j : F.points, ∫ y in (F.chart j).target,
      F.partition.weight j ((F.chart j).symm y) * g j y := by
    apply finiteChartIntegral_pos (F.chart) F.partition.weight volume g
      F.partition.weight_nonneg F.partition.sum_one F.partition.support_subset
      (fun j => (F.partition.smooth j j).continuousOn)
    · intro j y hy
      have hM : ContDiffOn ℝ ∞ (K j) (F.chart j).target :=
        hermitianMatrixFromKahlerForm_contDiffOn
          (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible ξ) j)
      have hEntries (a b : Fin m) : ContDiffAt ℝ ∞ (fun z => K j z a b) y :=
        ((contDiffOn_pi.mp ((contDiffOn_pi.mp hM) a)) b).contDiffAt ((F.chart j).open_target.mem_nhds hy)
      exact (matrixDet_re_contDiffAt hEntries).continuousAt.continuousWithinAt
    · exact fun j y hy => positiveHermitianDeterminant_re_pos (hK j y hy)
  have hScale : (∑ i : t, ∫ x in (c i).target, w i ((c i).symm x) * (r * f i x)) =
      r * ∑ i : t, ∫ x in (c i).target, w i ((c i).symm x) * f i x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    ring
  have hEq := productChartIntegral_factorization (fun i : t => c (i : Z)) F.chart w F.partition.weight
    volume volume (fun i x => r * f i x) g
  rw [hScale] at hEq
  have hI : normalizationFermatProductCanonicalIntegral F t w form =
      ∑ ij : t × F.points, ∫ z in (C F ((ij.1 : Z), ij.2)).target,
        productChartWeight w F.partition.weight ij ((C F ((ij.1 : Z), ij.2)).symm z) *
          ((r * f ij.1 z.1) * g ij.2 z.2) ∂((volume : Measure V).prod volume) := by
    unfold normalizationFermatProductCanonicalIntegral normalizationFermatProductCurvatureIntegral atlasCurvaturePowerIntegral
    apply Finset.sum_congr rfl
    intro ij _
    apply setIntegral_congr_fun (C F ((ij.1 : Z), ij.2)).open_target.measurableSet
    intro z hz
    exact congrArg (fun v => _ * v) (hPoint ij.1 ij.2 z hz)
  rw [hI]
  exact hEq.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity : 0 < r) hL) hR)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Kähler representative on the constructed product has
strictly negative canonical curvature pairing. -/
theorem normalizationFermatProductCanonicalIntegral_neg {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : T m) (form : closedChartTwoForms (C F) (A (C F)))
    (hform : (Submodule.Quotient.mk form : AtlasDeRhamTwo (C F) (A (C F))) ∈ kahlerChartClasses (C F) (A (C F)))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    normalizationFermatProductCanonicalIntegral F t w form < 0 := by
  obtain ⟨l, r, hl, hr, hSplit⟩ := normalizationFermatProductKahlerClass_split F o q _ hform
  obtain ⟨η, hη, hpη, hηClass⟩ := hl
  obtain ⟨ξ, hξ, hpξ, hξClass⟩ := hr
  let ψ := productClosedChartTwoFormAssembly normalizationComplexPoints_chartTransition_analyticAt
    F.analyticTransition (mem_chart_source V) F.mem_source η ξ
  have hClass : (Submodule.Quotient.mk form : AtlasDeRhamTwo (C F) (A (C F))) = Submodule.Quotient.mk ψ := by
    rw [productClosedChartTwoFormAssembly_class, hηClass, hξClass, hSplit]
  have hI : normalizationFermatProductCanonicalIntegral F t w form =
      normalizationFermatProductCanonicalIntegral F t w ψ :=
    normalizationFermatProductCurvatureIntegral_eq_of_classes_eq F t w hwOne hwSupp hwSmooth _ _ _ _ rfl hClass
  exact hI.trans_lt (normalizationFermatProductCanonicalIntegral_split_neg F q η ξ hη hξ hpη hpξ t w hwOne hwSupp hwSmooth)

end

end Uniruledness.AbelianCover
