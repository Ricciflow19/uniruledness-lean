import Mathlib.Analysis.Normed.Module.Basic

/-! Radial shortening to a nonnegative norm bound, including
continuity as both the radius and vector vary. -/

namespace Uniruledness.AbelianCover

open Metric Set

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restrict the norm of a vector to at most the prescribed
radius, keeping its direction. Negative radii are treated as zero. -/
def radialNormClamp (r : ℝ) (v : V) : V :=
  min 1 (max r 0 / ‖v‖) • v

/-- Radial shortening sets the norm to the smaller of its
current value and the nonnegative radius. -/
theorem norm_radialNormClamp (r : ℝ) (v : V) :
    ‖radialNormClamp r v‖ = min ‖v‖ (max r 0) := by
  by_cases hv : v = 0
  · simp [hv, radialNormClamp]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hCoeff : 0 ≤ min 1 (max r 0 / ‖v‖) :=
      le_min zero_le_one (div_nonneg (le_max_right _ _) hn.le)
    rw [radialNormClamp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCoeff, min_mul_of_nonneg _ _ hn.le,
      one_mul, div_mul_cancel₀ _ hn.ne']

/-- Inside the allowed radius, shortening fixes the vector. -/
theorem radialNormClamp_eq_self (r : ℝ) (v : V) (h : ‖v‖ ≤ r) : radialNormClamp r v = v := by
  by_cases hv : v = 0
  · simp [radialNormClamp, hv]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he : 1 ≤ max r 0 / ‖v‖ := (le_div_iff₀ hn).mpr (by simpa using h.trans (le_max_left r 0))
    rw [radialNormClamp, min_eq_left he, one_smul]

theorem continuous_radialNormClamp : Continuous (fun q : ℝ × V => radialNormClamp q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q.2 = 0
  · have h₀ : radialNormClamp q.1 q.2 = 0 := by simp [radialNormClamp, hq]
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [h₀, dist_zero_right, norm_radialNormClamp]
    apply (min_le_left _ _).trans_lt
    have hx' : dist x.2 q.2 < ε := (show dist x.2 q.2 ≤ dist x q by rw [Prod.dist_eq]; exact le_max_right _ _).trans_lt hx
    simpa only [hq, dist_zero_right] using hx'
  · have hNorm : ContinuousAt (fun x : ℝ × V => ‖x.2‖) q := continuous_snd.norm.continuousAt
    have hRad : ContinuousAt (fun x : ℝ × V => max x.1 0) q :=
      (continuous_fst.max continuous_const).continuousAt
    exact (continuousAt_const.min (hRad.div hNorm (norm_ne_zero_iff.mpr hq))).smul continuous_snd.continuousAt

end

end Uniruledness.AbelianCover
