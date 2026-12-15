import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Continuous maps into a higher-dimensional Euclidean space
can be approximated by smooth maps avoiding the origin. -/

namespace Uniruledness.AbelianCover

open Function Metric Set

noncomputable section

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- First smooth the map, then translate by a small vector omitted by
the image of the smooth map. -/
theorem exists_nonvanishing_contDiff_approx_of_finrank_lt {f : A → V} (hf : Continuous f)
    (hDim : Module.finrank ℝ A < Module.finrank ℝ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : A → V, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, g x ≠ 0) ∧ ∀ x, dist (g x) (f x) < ε := by
  obtain ⟨s, hs, hNear, _⟩ :=
    hf.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε / 2) continuous_const (fun _ => half_pos hε)
  have hDense := (hs.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank hDim
  obtain ⟨v, hv, hv'⟩ := (dense_iff_inter_open.mp hDense) (ball (0 : V) (ε / 2)) isOpen_ball
    ⟨0, mem_ball_self (half_pos hε)⟩
  have hNorm : ‖v‖ < ε / 2 := by
    simpa only [mem_ball, dist_zero_right] using hv
  refine ⟨fun x => s x - v, hs.sub contDiff_const, fun x h => hv' ⟨x, sub_eq_zero.mp h⟩, fun x => ?_⟩
  have hDist : dist (s x - v) (s x) = ‖v‖ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  calc
    dist (s x - v) (f x) ≤ dist (s x - v) (s x) + dist (s x) (f x) := dist_triangle _ _ _
    _ < ε := by rw [hDist]; linarith [hNear x]

end

end Uniruledness.AbelianCover
