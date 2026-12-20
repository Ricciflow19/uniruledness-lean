import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

import Uniruledness.AbelianCover.BackwardEscapeFromMorseCriticalSheets
import Uniruledness.AbelianCover.MorseNegativeAxisAcrossCriticalHeight

/-! A descending trajectory avoiding every critical backward limit in
its compact height band crosses the desired height transversely. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M]

set_option maxHeartbeats 3800000 in
/-- Distinct critical values and exclusion of all intervening backward
limits yield a transverse height hit, even if the desired height is
itself a critical value of the function elsewhere. -/
theorem exists_transverse_backward_height_hit_away_from_critical_points
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (A : CompactGradientLikeFlow (D := D) f)
    {x : M} {k : ℝ} (hk : k ≤ f x)
    (hCompact : IsCompact (f ⁻¹' Icc k (f x)))
    (hDistinct : InjOn f {y | mfderiv (J D) R f y = 0})
    (hPos : ∀ y, f y ∈ Icc k (f x) → mfderiv (J D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (J D) R f y (A.field y))
    (hFixed : ∀ y, mfderiv (J D) R f y = 0 → ∀ t, A.flow (y, t) = y)
    (hAvoid : ∀ p, f p ∈ Icc k (f x) → mfderiv (J D) R f p = 0 →
      ¬ Tendsto (fun t => A.flow (x, t)) atBot (𝓝 p)) :
    (x, k) ∈ transverseFlowHeightDomain f A.field A.flow := by
  have hEsc : ∃ t ≤ 0, f (A.flow (x, t)) < k := by
    rcases gradient_orbit_descends_past_or_converges_to_critical_point f hf A.field A.flow A.smooth_flow.continuous
      A.flow_zero A.integral_curve A.flow_add A.nonnegative_height hCompact hDistinct hPos with h | ⟨p, hp, hc, hLim⟩
    · exact h
    · exact (hAvoid p hp hc hLim).elim
  obtain ⟨t, ht, hBelow⟩ := hEsc
  have hCont : Continuous (fun s => f (A.flow (x, s))) :=
    hf.continuous.comp (A.smooth_flow.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hCont.continuousOn
    (show k ∈ Icc (f (A.flow (x, t))) (f (A.flow (x, 0))) from ⟨hBelow.le, (A.flow_zero x).symm ▸ hk⟩)
  change f (A.flow (x, s)) = k at hs

  let y := A.flow (x, s)
  have hy : f y ∈ Icc k (f x) := by
    change f (A.flow (x, s)) ∈ Icc k (f x)
    rw [hs]
    exact ⟨le_rfl, hk⟩
  have hReg : mfderiv (J D) R f y ≠ 0 := by
    intro hc
    apply hAvoid y hy hc
    apply (tendsto_atBot_orbit_time_shift_iff A.flow A.flow_zero A.flow_add x y s).mp
    change Tendsto (fun t => A.flow (y, t)) atBot (𝓝 y)
    simpa only [hFixed y hc] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => y) atBot (𝓝 y))
  exact ⟨s, hs, hPos y hy hReg⟩

end

end Uniruledness.AbelianCover
