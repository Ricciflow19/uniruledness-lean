import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers
import Uniruledness.AbelianCover.CoordinateTopFormChangeOfVariables
import Uniruledness.AbelianCover.HolomorphicAtlasChange

/-!
# The exterior derivative of compatible forms on a complex atlas
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {M E I : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [CompleteSpace E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {c : I → OpenPartialHomeomorph M E}

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior differentiation preserves compatibility of smooth real
forms across the holomorphic coordinate changes of an atlas. -/
theorem smoothCompatibleChartForms_exteriorDerivative {n : ℕ}
    (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (θ : smoothCompatibleChartForms c (holomorphicAtlasDerivative c) n) :
    (fun i => extDeriv (θ.val i)) ∈ smoothCompatibleChartForms c (holomorphicAtlasDerivative c) (n + 1) := by
  refine ⟨fun i => contDiffOn_extDeriv_smooth (c i).open_target (θ.property.1 i), ?_⟩
  intro i j x hx
  let T := (c i).symm.trans (c j)
  let A (y : E) := (holomorphicAtlasDerivative c i j y).restrictScalars ℝ
  have hD (y : E) (hy : y ∈ T.source) : HasFDerivAt T (A y) y :=
    (hTrans i j y hy).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hSmooth : ContDiffAt ℝ 2 T x :=
    (hTrans i j x hx).contDiffAt.restrict_scalars ℝ
  have hxj : (c i).symm x ∈ (c j).source := hx.2
  have hY : T x ∈ (c j).target := (c j).map_source hxj
  have hθ : DifferentiableAt ℝ (θ.val j) (T x) :=
    ((θ.property.1 j).contDiffAt ((c j).open_target.mem_nhds hY)).differentiableAt (by simp)
  exact extDeriv_eq_pullback_on_chart T A (θ.val i) (θ.val j) x hx hSmooth hθ hD
    (θ.property.2 i j)

/-- On a complex atlas, the exterior derivative of a smooth compatible
one-form is a smooth closed two-form with the given primitive. -/
def closedChartTwoForm_of_oneForm
    (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (θ : smoothCompatibleChartForms c (holomorphicAtlasDerivative c) 1) :
    closedChartTwoForms c (holomorphicAtlasDerivative c) :=
  ⟨fun i => extDeriv (θ.val i),
    ⟨smoothCompatibleChartForms_exteriorDerivative hTrans θ, fun i x hx =>
      extDeriv_extDeriv_apply ((θ.property.1 i).contDiffAt ((c i).open_target.mem_nhds hx)) (by simp)⟩⟩

end

end Uniruledness.AbelianCover
