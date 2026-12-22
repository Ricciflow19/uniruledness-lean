import Uniruledness.AbelianCover.CompactHolomorphicStokes
import Uniruledness.AbelianCover.NormalizationRealManifold
import Uniruledness.AppendixA.ComplexSegreTopology

/-!
# Stokes' theorem on the complex points of the normalization
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationStokes_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance normalizationStokes_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

local instance normalizationStokes_realAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold

local instance normalizationStokes_realSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

/-- The chart transitions on the normalization are holomorphic. -/
theorem normalizationComplexPoints_chartTransition_analyticAt (i j : Z) (x : V)
    (hx : x ∈ ((chartAt V i).symm.trans (chartAt V j)).source) :
    AnalyticAt ℂ ((chartAt V i).symm.trans (chartAt V j)) x := by
  let C := (normalizationComplexPoint_has_analyticChart i).choose
  let D := (normalizationComplexPoint_has_analyticChart j).choose
  change x ∈ (C.chart.symm.trans D.chart).source at hx
  have hi : x ∈ C.chart.target ∧ C.chart.symm x ∈ D.chart.source := hx
  change AnalyticAt ℂ (fun y => D.chart (C.chart.symm y)) x
  exact C.transition_analyticAt D x hi.1 hi.2

/-- The chart transitions on the normalization are twice differentiable over ℂ. -/
theorem normalizationComplexPoints_chartTransition_contDiffAt (i j : Z) (x : V)
    (hx : x ∈ ((chartAt V i).symm.trans (chartAt V j)).source) :
    ContDiffAt ℂ 2 ((chartAt V i).symm.trans (chartAt V j)) x :=
  (normalizationComplexPoints_chartTransition_analyticAt i j x hx).contDiffAt

/-- The partition-of-unity integral of an exact top form vanishes
on the actual compact complex manifold of normalization points. -/
theorem normalizationComplexPoints_integral_extDeriv_eq_zero
    (b : Module.Basis (Fin 6) ℝ V) (form : Z → V → V [⋀^Fin 5]→L[ℝ] ℝ)
    {μ : Measure V} [IsAddHaarMeasure μ]
    (hSmooth : ∀ i, ContDiffOn ℝ 1 (form i) (chartAt V i).target)
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      form i x = (form j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ)) :
    ∃ t : Finset Z, ∃ p : t → Z → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt V (i : Z)).source) ∧
      (∑ i : t, ∫ x in (chartAt V (i : Z)).target,
        p i ((chartAt V (i : Z)).symm x) * extDeriv (form i) x b ∂μ) = 0 := by
  exact compactHolomorphicChartedSpace_stokes b form hSmooth
    normalizationComplexPoints_chartTransition_contDiffAt hForm

end

end Uniruledness.AbelianCover
