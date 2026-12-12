import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Uniruledness.AbelianCover.RelativeHermitianCurvature

/-!
# The global ratio of Hermitian determinant densities
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set Topology

noncomputable section

variable {X E A I : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [Fintype I] [DecidableEq I]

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
  classical
  let localRatio (a : A) (x : X) :=
    (H a (chart a x)).det.re / (G a (chart a x)).det.re
  let chosen (x : X) : A := Classical.choose (hCover x)
  let ratio (x : X) := localRatio (chosen x) x
  have hRatio (a : A) (x : X) (hx : x ∈ (chart a).source) : ratio x = localRatio a x := by
    obtain ⟨P, hP, hHP, hGP⟩ := hChange (chosen x) a x (Classical.choose_spec (hCover x)) hx
    change (H (chosen x) (chart (chosen x) x)).det.re /
      (G (chosen x) (chart (chosen x) x)).det.re = _
    rw [hHP, hGP]
    exact hermitianDeterminantDensity_ratio_invariant _ _ P hP
  have hContinuous : Continuous ratio := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨a, ha⟩ := hCover x
    have hLocal : ContinuousOn (localRatio a) (chart a).source :=
      ((hH a).div (hG a) (fun y hy => (hPositive a y hy).ne')).comp
        (chart a).continuousOn (chart a).mapsTo
    have hNear : (chart a).source ∈ 𝓝 x := (chart a).open_source.mem_nhds ha
    have hNear' : ∀ᶠ y in 𝓝 x, y ∈ (chart a).source := hNear
    exact (hLocal.continuousAt hNear).congr_of_eventuallyEq (hNear'.mono (hRatio a))
  refine ⟨⟨ratio, hContinuous⟩, hRatio, ?_⟩
  intro f hf
  ext x
  obtain ⟨a, ha⟩ := hCover x
  exact (hf a x ha).trans (hRatio a x ha).symm

end

end Uniruledness.AbelianCover
