import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Finite refinements by charts with ball targets
-/

namespace Uniruledness.AbelianCover

open Set Metric Filter
open scoped Topology

noncomputable section

variable {N F J : Type*} [TopologicalSpace N] [NormedAddCommGroup F]

/-- Restrict an open chart to a ball contained in its target. -/
def ballTargetChart (d : OpenPartialHomeomorph N F) (x : F) (r : ℝ) :
    OpenPartialHomeomorph N F :=
  d.trans (OpenPartialHomeomorph.ofSet (ball x r) isOpen_ball)

theorem ballTargetChart_source (d : OpenPartialHomeomorph N F) (x : F) (r : ℝ) :
    (ballTargetChart d x r).source = d.source ∩ d ⁻¹' ball x r := rfl

theorem ballTargetChart_target {d : OpenPartialHomeomorph N F} {x : F} {r : ℝ}
    (h : ball x r ⊆ d.target) :
    (ballTargetChart d x r).target = ball x r :=
  inter_eq_left.mpr h

set_option backward.isDefEq.respectTransparency false in
/-- On a compact space, a covering atlas admits a finite refinement
whose new chart targets are positive-radius balls. -/
theorem exists_finite_ballTargetChart_cover [CompactSpace N]
    (d : J → OpenPartialHomeomorph N F) (s : N → J) (hs : ∀ q, q ∈ (d (s q)).source) :
    ∃ K : Finset N, ∃ r : K → ℝ, (∀ q, 0 < r q) ∧
      (∀ q : K, ball (d (s q) q) (r q) ⊆ (d (s q)).target) ∧
      ∀ p : N, ∃ q : K, p ∈ (ballTargetChart (d (s q)) (d (s q) q) (r q)).source := by
  classical
  have hX (q : N) : d (s q) q ∈ (d (s q)).target := (d (s q)).map_source (hs q)
  choose r hPos hR using fun q => Metric.isOpen_iff.mp (d (s q)).open_target _ (hX q)
  let U (q : N) := (ballTargetChart (d (s q)) (d (s q) q) (r q)).source
  have hU (q : N) : IsOpen (U q) := (ballTargetChart (d (s q)) (d (s q) q) (r q)).open_source
  have hCover : univ ⊆ ⋃ q, U q :=
    fun q _ => mem_iUnion.mpr ⟨q, ⟨hs q, mem_ball_self (hPos q)⟩⟩
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U hU hCover
  refine ⟨K, fun q => r q, fun q => hPos q, fun q => hR q, fun p => ?_⟩
  obtain ⟨q, hQ⟩ := mem_iUnion.mp (hK (mem_univ p))
  obtain ⟨hq, hp⟩ := mem_iUnion.mp hQ
  exact ⟨⟨q, hq⟩, hp⟩

variable [NormedSpace ℂ F]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting chart targets to balls preserves analyticity of all transitions. -/
theorem ballTargetChart_transition_analyticAt
    (d : J → OpenPartialHomeomorph N F)
    (hd : ∀ j k x, x ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ ((d j).symm.trans (d k)) x)
    (j k : J) (b b' : F) (r r' : ℝ) (x : F)
    (hj : ball b r ⊆ (d j).target)
    (hx : x ∈ ((ballTargetChart (d j) b r).symm.trans (ballTargetChart (d k) b' r')).source) :
    AnalyticAt ℂ ((ballTargetChart (d j) b r).symm.trans (ballTargetChart (d k) b' r')) x := by
  have hx₁ : x ∈ (d j).target := hj ((ballTargetChart_target hj) ▸ hx.1)
  have hx₂ : (d j).symm x ∈ (d k).source := hx.2.1
  exact hd j k x ⟨hx₁, hx₂⟩

end

end Uniruledness.AbelianCover
