import Uniruledness.AbelianCover.NormalizationFermatProductCanonicalCurvature
import Uniruledness.AbelianCover.ProductKahlerCurvatureDensity
import Uniruledness.AbelianCover.ProductChartIntegralFactorization
import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePowerPairing
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamRestriction
import Mathlib.MeasureTheory.Group.Measure

/-!
# Integrating curvature classes on the constructed Fermat products
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ

local instance fermatProductIntegral_normalizationCharted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : I → OpenPartialHomeomorph X E) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart

/-- The fixed integration basis of the normalization times a Fermat power. -/
def normalizationFermatProductIntegrationBasis (m : ℕ) :
    Module.Basis (Fin (2 * (2 + m) + 2)) ℝ (V × W m) :=
  productHermitianRealBasisOfDim (Nat.add_right_comm 2 1 m)

private abbrev finiteChartIndex {m : ℕ} (F : FermatPowerConvexAtlas m) (t : Finset Z)
    (i : t × F.points) : Z × F.points := (i.1, i.2)

/-- The finite chart integral of a curvature form paired with the
top complementary power of another closed two-form. -/
def normalizationFermatProductCurvatureIntegral {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ) (D form : closedChartTwoForms (C F) (A (C F))) : ℝ :=
  let e := C F ∘ finiteChartIndex F t
  let R := closedChartTwoForms_restrict (C F) (A (C F)) (finiteChartIndex F t)
  atlasCurvaturePowerIntegral (μ := (volume : Measure V).prod (volume : Measure (W m)))
    e (A e) (productChartWeight w F.partition.weight) (2 + m)
    (normalizationFermatProductIntegrationBasis m) (R D) (R form)

/-- The curvature integral for the canonical reference metric. -/
def normalizationFermatProductCanonicalIntegral {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ) (form : closedChartTwoForms (C F) (A (C F))) : ℝ :=
  normalizationFermatProductCurvatureIntegral F t w (normalizationFermatProductCanonicalCurvature F) form

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- On the constructed products, the curvature integral depends only
on the two real de Rham classes. -/
theorem normalizationFermatProductCurvatureIntegral_eq_of_classes_eq {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target)
    (D D' form form' : closedChartTwoForms (C F) (A (C F)))
    (hD : (Submodule.Quotient.mk D : AtlasDeRhamTwo (C F) (A (C F))) = Submodule.Quotient.mk D')
    (hForm : (Submodule.Quotient.mk form : AtlasDeRhamTwo (C F) (A (C F))) = Submodule.Quotient.mk form') :
    normalizationFermatProductCurvatureIntegral F t w D form =
      normalizationFermatProductCurvatureIntegral F t w D' form' := by
  let s := finiteChartIndex F t
  let e := C F ∘ s
  let R := closedChartTwoForms_restrict (C F) (A (C F)) s
  let Q := atlasDeRhamTwo_restrictLinear (C F) (A (C F)) s
  have hD' : R D - R D' ∈ exactChartTwoForms e (A e) :=
    (atlasDeRhamTwo_classes_eq_iff e (A e) _ _).mp (congrArg Q hD)
  have hForm' : R form - R form' ∈ exactChartTwoForms e (A e) :=
    (atlasDeRhamTwo_classes_eq_iff e (A e) _ _).mp (congrArg Q hForm)
  let p := productChartWeight w F.partition.weight
  let μ := (volume : Measure V).prod (volume : Measure (W m))
  letI : μ.IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure (W m))
  have hpOne := productChartWeight_sum_one w F.partition.weight hwOne F.partition.sum_one
  have hpSupp := productChartWeight_support (fun i : t => c (i : Z)) F.chart w F.partition.weight
    hwSupp F.partition.support_subset
  have hpSmooth := productChartWeight_contDiffOn (fun i : t => c (i : Z)) F.chart w F.partition.weight
    hwSmooth (fun i j => (F.partition.smooth i j).of_le (by simp))
  let hFull := holomorphicProductCharts_transition_analyticAt c F.chart
    normalizationComplexPoints_chartTransition_analyticAt F.analyticTransition
  have hT (i j : t × F.points) (x : V × W m) (hx : x ∈ ((e i).symm.trans (e j)).source) :
      AnalyticAt ℂ ((e i).symm.trans (e j)) x := hFull (s i) (s j) x hx
  let b := normalizationFermatProductIntegrationBasis m
  have hLeft := atlasCurvaturePowerIntegral_eq_of_exact_left (μ := μ) e (A e) p hpOne hpSupp hpSmooth
    (fun i j x hx => (hT i j x hx).contDiffAt)
    (fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt) (2 + m) b
    (R D) (R D') (R form) hD'
  have hRight (k : ℕ) (hk : 0 < k) (basis : Module.Basis (Fin (2 * k + 2)) ℝ (V × W m)) :
      atlasCurvaturePowerIntegral (μ := μ) e (A e) p k basis (R D') (R form) =
        atlasCurvaturePowerIntegral (μ := μ) e (A e) p k basis (R D') (R form') := by
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      exact atlasCurvaturePowerIntegral_eq_of_exact_right (μ := μ) e (A e) p hpOne hpSupp hpSmooth
        (fun i j x hx => (hT i j x hx).contDiffAt)
        (fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt) k basis
        (R D') (R form) (R form') hForm'
  exact hLeft.trans (hRight (2 + m) (by omega) b)

end

end Uniruledness.AbelianCover
