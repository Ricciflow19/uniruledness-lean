import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Constancy from vanishing derivatives in local coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Set Metric
open scoped Topology

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing real derivatives in a covering atlas imply local constancy. -/
theorem isLocallyConstant_of_chart_fderiv_eq_zero
    (c : I → OpenPartialHomeomorph M E) (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
    (g : M → ℝ)
    (hD : ∀ i x, x ∈ (c i).target →
      DifferentiableAt ℝ (g ∘ (c i).symm) x ∧ fderiv ℝ (g ∘ (c i).symm) x = 0) :
    IsLocallyConstant g := by
  refine (IsLocallyConstant.iff_eventually_eq g).mpr fun p => ?_
  let i := s p
  let x := c i p
  have hp : p ∈ (c i).source := hs p
  have hx : x ∈ (c i).target := (c i).map_source hp
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (c i).open_target x hx
  have hV := (c i).continuousAt hp
  filter_upwards [hV.eventually (isOpen_ball.eventually_mem (mem_ball_self hr)),
    (c i).open_source.eventually_mem hp] with q hq hqS
  have he := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := g ∘ (c i).symm)
    (convex_ball x r).isPreconnected
    (fun z hz => (hD i z (hBall hz)).1.differentiableWithinAt)
    (fun z hz => (hD i z (hBall hz)).2) hq (mem_ball_self hr)
  change g ((c i).symm (c i q)) = g ((c i).symm (c i p)) at he
  rwa [(c i).left_inv hqS, (c i).left_inv hp] at he

end Uniruledness.AbelianCover
