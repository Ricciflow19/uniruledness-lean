import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Choose regular interfaces strictly inside prescribed
neighborhoods of the two compact orbit endpoints. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set Topology
open scoped Topology

/-- A condition valid near each endpoint remains valid on
a short closed end interval and as a germ at its interior
interface. -/
theorem exists_compact_orbit_interface_parameters
    (P₀ P₁ : ℝ → Prop) (hP₀ : ∀ᶠ s in 𝓝 0, P₀ s) (hP₁ : ∀ᶠ s in 𝓝 1, P₁ s) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      (∀ s ∈ Icc 0 a, P₀ s) ∧ (∀ s ∈ Icc b 1, P₁ s) ∧
      (∀ᶠ s in 𝓝 a, P₀ s) ∧ (∀ᶠ s in 𝓝 b, P₁ s) := by
  obtain ⟨r₀, hr₀, h₀⟩ := Metric.mem_nhds_iff.mp hP₀
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.mp hP₁
  let a := min (r₀ / 2) (1 / 4)
  let b := 1 - min (r₁ / 2) (1 / 4)
  have ha : 0 < a := lt_min (half_pos hr₀) (by norm_num)
  have hb : b < 1 := sub_lt_self _ (lt_min (half_pos hr₁) (by norm_num))
  have hab : a < b := by
    have hleft : a ≤ 1 / 4 := min_le_right _ _
    have hright : 3 / 4 ≤ b := by
      dsimp [b]
      linarith [min_le_right (r₁ / 2) ((1 : ℝ) / 4)]
    linarith
  have hleft (s : ℝ) (hs : s ∈ Icc 0 a) : s ∈ ball (0 : ℝ) r₀ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hright (s : ℝ) (hs : s ∈ Icc b 1) : s ∈ ball (1 : ℝ) r₁ := by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    have hUpper : min (r₁ / 2) (1 / 4) < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
    have hLower : 1 - min (r₁ / 2) (1 / 4) ≤ s := hs.1
    linarith
  exact ⟨a, b, ha, hab, hb, fun s hs => h₀ (hleft s hs), fun s hs => h₁ (hright s hs),
    (isOpen_ball.eventually_mem (hleft a ⟨ha.le, le_rfl⟩)).mono h₀,
    (isOpen_ball.eventually_mem (hright b ⟨le_rfl, hb.le⟩)).mono h₁⟩

end Uniruledness.AbelianCover
