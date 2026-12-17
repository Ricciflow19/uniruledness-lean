import Uniruledness.AbelianCover.HermitianLineCurvatureClassFrame
import Uniruledness.AbelianCover.HolomorphicLinearChartCurvatureRestriction
import Uniruledness.AbelianCover.HolomorphicLineSectionFrameChange

/-!
# Triviality of restricted line curvature from a nonvanishing section
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Set
open scoped ContDiff

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  {f : N → M} (k : J → I) (L : J → F →L[ℂ] E)
  (hL : ∀ j x, x ∈ (d j).target → L j x ∈ (c (k j)).target ∧
    f ((d j).symm x) = (c (k j)).symm (L j x))
  (hC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  {g : I → I → E → ℂ}
  (hg : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ (g i j) x)
  (hg₀ : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → g i j x ≠ 0)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a holomorphic line section in linear submanifold coordinates. -/
def ChartHolomorphicLineSection.linearChartRestriction (s : ChartHolomorphicLineSection c g) :
    ChartHolomorphicLineSection d (fun i j x => g (k i) (k j) (L i x)) where
  coefficient i x := s.coefficient (k i) (L i x)
  analyticAt i x hx := (s.analyticAt (k i) _ (hL i x hx).1).comp ((L i).analyticAt x)
  transition i j q hi hj := by
    have hI := hL i (d i q) ((d i).map_source hi)
    have hJ := hL j (d j q) ((d j).map_source hj)
    rw [(d i).left_inv hi] at hI
    rw [(d j).left_inv hj] at hJ
    have hi' : f q ∈ (c (k i)).source := hI.2.symm ▸ (c (k i)).map_target hI.1
    have hj' : f q ∈ (c (k j)).source := hJ.2.symm ▸ (c (k j)).map_target hJ.1
    have hI' : c (k i) (f q) = L i (d i q) := by rw [hI.2, (c (k i)).right_inv hI.1]
    have hJ' : c (k j) (f q) = L j (d j q) := by rw [hJ.2, (c (k j)).right_inv hJ.1]
    simpa only [hI', hJ'] using s.transition (k i) (k j) (f q) hi' hj'

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A line with a section nowhere zero on the submanifold has zero restricted
real curvature class. -/
theorem linearChartRestrictionDeRhamTwo_curvature_eq_zero_of_section
    (m : ChartHermitianLineMetric c g) (s : ChartHolomorphicLineSection c g)
    (hs : ∀ i x, x ∈ (d i).target → s.coefficient (k i) (L i x) ≠ 0) :
    let ambientCurvature := chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c) g hC
      (fun i j x hx => (hC i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m
    linearChartRestrictionDeRhamTwo k L hL hC hD (Submodule.Quotient.mk ambientCurvature) = 0 := by
  let n := m.linearChartRestriction k L hL
  let t := s.linearChartRestriction k L hL
  let h := lineTransition_linearChartRestriction k L hL hg hg₀
  let u : ChartHermitianLineMetric d (fun _ _ _ => 1) := ⟨fun _ _ => 1, fun _ => contDiffOn_const,
    fun _ _ _ => zero_lt_one, fun _ _ _ _ _ => by simp⟩
  refine (linearChartRestrictionDeRhamTwo_curvature k L hL hC hD hg hg₀ m).trans ?_
  have hFrame := chartHermitianLineMetric_curvatureClass_eq_of_changeFrame (f := t.coefficient)
    (holomorphicAtlasDerivative d) hD (fun i j x hx => (hD i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2)
    (fun _ _ _ _ => analyticAt_const) (fun _ _ _ _ => one_ne_zero)
    t.analyticAt hs (fun i j q hi hj => by rw [mul_one]; exact (t.transition i j q hi hj).symm) n u
  refine hFrame.symm.trans ?_
  change _ = Submodule.Quotient.mk (0 : closedChartTwoForms d (holomorphicAtlasDerivative d))
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x _ => ?_⟩
  change hermitianLineCurvature (fun _ : F => 1) x - 0 = extDeriv (0 : F → F [⋀^Fin 1]→L[ℝ] ℝ) x
  have hZero : hermitianLineCurvature (fun _ : F => 1) x = 0 := by
    simpa only [zpow_zero, Int.cast_zero, zero_smul] using
      hermitianLineCurvature_zpow (m := fun _ : F => 1) (x := x) contDiffAt_const zero_lt_one 0
  rw [hZero, sub_zero, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
