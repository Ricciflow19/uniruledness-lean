import Uniruledness.AbelianCover.EntireOneOneCurvaturePotential
import Uniruledness.AbelianCover.LocalCurvaturePotentialCechClass
import Uniruledness.AbelianCover.ToricAnalyticCechCover
import Uniruledness.AbelianCover.ToricWallDeRhamPeriod

/-!
# Real curvature potentials on the full toric vertex opens
-/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev A (i j : MaximalChart) (x : V) := fderiv ℂ ((C i).symm.trans (C j)) x
private abbrev U := toricAnalyticVertexOpen

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the actual affine vertex chart cover, any closed real (1,1)
form has real smooth curvature potentials defined on the full opens. -/
theorem exists_toricVertexCurvaturePotentials (η : closedChartTwoForms C A)
    (hType : η ∈ realOneOneChartForms C A) :
    ∃ p : LocalCurvaturePotentials C U η.val,
      ∀ j i x, x ∈ cotangentChartDomain C (U j) i →
        ContDiffAt ℝ ∞ (p.potential j ∘ (C i).symm) x := by
  have hLocal (j : MaximalChart) : ∃ p : V → ℝ, ContDiff ℝ ∞ p ∧
      ∀ x, extDeriv (complexPotentialOneForm p) x = η.val j x := by
    have hη := smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) j
    rw [toricComplexVertexChart_target_univ,contDiffOn_univ] at hη
    have hTarget (x : V) : x ∈ (C j).target := by rw [toricComplexVertexChart_target_univ]; trivial
    exact exists_realOneOneCurvaturePotential_entire (η.val j) hη
      (fun x => closedChartTwoForms_closed η j x (hTarget x)) (fun x => hType j x (hTarget x))
  choose p hp hEq using hLocal
  let f (j : MaximalChart) (q : toricComplexPoints) := p j (C j q)
  have hIn (j i : MaximalChart) (x : V) (hx : x ∈ cotangentChartDomain C (U j) i) :
      x ∈ ((C i).symm.trans (C j)).source := ⟨hx.1,hx.2⟩
  have hSmooth (j i : MaximalChart) (x : V) (hx : x ∈ cotangentChartDomain C (U j) i) :
      ContDiffAt ℝ ∞ (f j ∘ (C i).symm) x := by
    have ht : AnalyticAt ℂ ((C i).symm.trans (C j)) x :=
      toricComplexVertexChart_transition_analyticAt i j x (hIn j i x hx)
    exact (hp j).contDiffAt.comp x (ht.contDiffAt.restrict_scalars ℝ)
  refine ⟨{ potential := f, smooth := fun j i x hx => (hSmooth j i x hx).of_le (by simp),
    curvature := ?_ }, hSmooth⟩
  intro j i x hx
  let T := (C i).symm.trans (C j)
  have ht : AnalyticAt ℂ T x := toricComplexVertexChart_transition_analyticAt i j x (hIn j i x hx)
  have hφ : ContDiffAt ℝ 2 (p j) (T x) := (hp j).contDiffAt.of_le (by simp)
  have hR : fderiv ℝ T x = (fderiv ℂ T x).restrictScalars ℝ :=
    (ht.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  change extDeriv (complexPotentialOneForm (p j ∘ T)) x = _
  rw [extDeriv_complexPotentialOneForm_comp_of_holomorphic hφ ht,hEq j,hR]
  exact (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) i j x (hIn j i x hx)).symm

end
end Uniruledness.AbelianCover
