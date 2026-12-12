import Uniruledness.AbelianCover.NormalizationWallAffineStokes
import Uniruledness.AbelianCover.NormalizationWallKahlerPositivity
import Uniruledness.AbelianCover.WallExactTwoFormArea

/-!
# The exact-form relation on the lifted exceptional wall
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Metric ContinuousAlternatingMap Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallExact_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (a : Z) := chartAt V a


variable (θ : Z → V → V →L[ℝ] ℝ)
  (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (c i).target)
  (hθForm : ∀ i j : Z, ∀ x ∈ ((c i).symm.trans (c j)).source,
    θ i x = (θ j (((c i).symm.trans (c j)) x)).comp
      ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ))

include hθ hθForm in
/-- Two real two-forms differing by a global exact term give the same
area pairing on the actual exceptional wall sphere. -/
theorem normalizationExceptionalWallAreaIntegral_eq_of_exact_difference
    (η ξ : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hCont : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i, ContinuousOn (σ i) (c i).target)
    (hForm : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i j : Z, ∀ x ∈ ((c i).symm.trans (c j)).source,
        σ i x = (σ j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
          ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ))
    (hExact : ∀ i x, x ∈ (c i).target → η i x - ξ i x = extDeriv (fun y => ofSubsingleton ℝ V ℝ (0 : Fin 1) (θ i y)) x) :
    (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η e z) =
      ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity ξ e z :=
  normalizationWallAreaIntegral_eq_of_exact_difference normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt normalizationExceptionalWallAffineLift_inv
    θ hθ hθForm η ξ hCont hForm hExact

end

end Uniruledness.AbelianCover
