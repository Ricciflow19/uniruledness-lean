import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Uniruledness.AbelianCover.RelativeHermitianCurvature

/-!
# The global ratio of Hermitian determinant densities
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set Topology
open scoped ContDiff

noncomputable section

variable {X E A I : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [Fintype I] [DecidableEq I]

/-- Compatible continuous functions in charts glue to a unique
continuous function on the underlying space. -/
theorem existsUnique_continuousChartFunction
    (chart : A → OpenPartialHomeomorph X E) (f : A → E → ℝ)
    (hCover : ∀ x, ∃ a, x ∈ (chart a).source)
    (hCont : ∀ a, ContinuousOn (f a) (chart a).target)
    (hSame : ∀ a b x, x ∈ (chart a).source → x ∈ (chart b).source →
      f a (chart a x) = f b (chart b x)) :
    ∃! F : C(X, ℝ), ∀ a x, x ∈ (chart a).source → F x = f a (chart a x) := by
  classical
  let chosen (x : X) : A := Classical.choose (hCover x)
  let F (x : X) := f (chosen x) (chart (chosen x) x)
  have hPoint (a : A) (x : X) (hx : x ∈ (chart a).source) : F x = f a (chart a x) :=
    hSame (chosen x) a x (Classical.choose_spec (hCover x)) hx
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨a, ha⟩ := hCover x
    have hChart := (hCont a).comp (chart a).continuousOn (chart a).mapsTo
    have hNear := (chart a).open_source.eventually_mem ha
    exact (hChart.continuousAt ((chart a).open_source.mem_nhds ha)).congr_of_eventuallyEq
      (hNear.mono (hPoint a))
  refine ⟨⟨F, hF⟩, hPoint, ?_⟩
  intro G hG
  ext x
  obtain ⟨a, ha⟩ := hCover x
  exact (hG a x ha).trans (hPoint a x ha).symm

/-- The ratio of the determinants of two Hermitian metrics glues
over an atlas whenever their matrices change by the same invertible
frame transformations. -/
theorem existsUnique_continuousHermitianDeterminantRatio
    (chart : A → OpenPartialHomeomorph X E)
    (H G : A → E → Matrix I I ℂ)
    (hCover : ∀ x, ∃ a, x ∈ (chart a).source)
    (hH : ∀ a, ContinuousOn (fun y => (H a y).det.re) (chart a).target)
    (hG : ∀ a, ContinuousOn (fun y => (G a y).det.re) (chart a).target)
    (hPositive : ∀ a y, y ∈ (chart a).target → 0 < (G a y).det.re)
    (hChange : ∀ a b x, x ∈ (chart a).source → x ∈ (chart b).source →
      ∃ P : Matrix I I ℂ, P.det ≠ 0 ∧
        H a (chart a x) = Pᴴ * H b (chart b x) * P ∧
        G a (chart a x) = Pᴴ * G b (chart b x) * P) :
    ∃! f : C(X, ℝ), ∀ a x, x ∈ (chart a).source →
      f x = (H a (chart a x)).det.re / (G a (chart a x)).det.re := by
  apply existsUnique_continuousChartFunction chart (fun a y => (H a y).det.re / (G a y).det.re) hCover
  · intro a
    exact (hH a).div (hG a) (fun y hy => (hPositive a y hy).ne')
  · intro a b x ha hb
    obtain ⟨P, hP, hHP, hGP⟩ := hChange a b x ha hb
    rw [hHP, hGP]
    exact hermitianDeterminantDensity_ratio_invariant _ _ P hP

/-- The logarithm of a global determinant ratio supplies the local
curvature primitive in every chart of the atlas. -/
theorem relativeHermitianCurvature_from_globalRatio
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (chart : OpenPartialHomeomorph X V) (f : X → ℝ) (H G : V → Matrix I I ℂ) (x : V)
    (hx : x ∈ chart.target)
    (hRatio : ∀ y ∈ chart.target, f (chart.symm y) = (H y).det.re / (G y).det.re)
    (hH : ContDiffAt ℝ 2 (fun y => (H y).det.re) x) (hG : ContDiffAt ℝ 2 (fun y => (G y).det.re) x)
    (hH₀ : 0 < (H x).det.re) (hG₀ : 0 < (G x).det.re) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x -
      extDeriv (complexPotentialOneForm (fun y => Real.log (G y).det.re)) x =
        extDeriv (complexPotentialOneForm (fun y => Real.log (f (chart.symm y)))) x := by
  have hLog : (fun y => Real.log (f (chart.symm y))) =ᶠ[𝓝 x]
      fun y => Real.log ((H y).det.re / (G y).det.re) := by
    filter_upwards [chart.open_target.eventually_mem hx] with y hy
    rw [hRatio y hy]
  have hOne : complexPotentialOneForm (fun y => Real.log (f (chart.symm y))) =ᶠ[𝓝 x]
      complexPotentialOneForm (fun y => Real.log ((H y).det.re / (G y).det.re)) := by
    filter_upwards [hLog.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexPotentialOneForm, hy]
  rw [hOne.extDeriv_eq]
  exact hermitianDeterminantCurvature_difference_exact hH hG hH₀ hG₀

end

end Uniruledness.AbelianCover
