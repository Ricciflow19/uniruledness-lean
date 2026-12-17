import Uniruledness.AbelianCover.NonvanishingSmoothApprox
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! A map from a low-dimensional retract of Euclidean space can be
homotoped off a framed tubular core by perturbing only its normal
coordinate. The homotopy fixes any part separated from the core. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped Topology unitInterval

noncomputable section

private def radialCutoff (a x : ℝ) := max 0 (min 1 ((2 * a - x) / a))

private theorem radialCutoff_nonneg (a x : ℝ) : 0 ≤ radialCutoff a x := le_max_left _ _

private theorem radialCutoff_le_one (a x : ℝ) : radialCutoff a x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem radialCutoff_eq_zero {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) :
    radialCutoff a x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ha.le))

private theorem radialCutoff_eq_one {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) : radialCutoff a x = 1 := by
  rw [radialCutoff, min_eq_left ((le_div_iff₀ ha).mpr (by linarith)), max_eq_right zero_le_one]

variable {A V W P Y : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace Y]

set_option maxHeartbeats 3800000 in
/-- Push the map off the core inside the open tube. Every track
starting in the tube stays there, and points outside stay fixed. -/
theorem framedTube_exists_supported_relative_push_off
    (tube : OpenPartialHomeomorph (P × V) W)
    {b r : ℝ} (hb : 0 < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (embed : C(Y, A)) (retract : C(A, Y)) (hRetract : LeftInverse retract embed)
    (hDim : Module.finrank ℝ A < Module.finrank ℝ V)
    (f : C(Y, W)) {S : Set Y} (hS : IsCompact S) (hPositiveS : ∀ y ∈ S, 0 < ρ (f y)) :
    ∃ g : C(Y, {w : W | 0 < ρ w}),
      ∃ H : f.HomotopyRel
          ((⟨Subtype.val, continuous_subtype_val⟩ : C({w : W | 0 < ρ w}, W)).comp g) S,
        (∀ t y, b ≤ ρ (f y) → H (t, y) = f y) ∧
        ∀ t y, ρ (f y) < b → ρ (H (t, y)) < b := by
  obtain ⟨η, hη, hSep⟩ : ∃ η > 0, ∀ y ∈ S, η ≤ ρ (f y) := by
    by_cases hNE : S.Nonempty
    · obtain ⟨y, hy, hMin⟩ := hS.exists_isMinOn hNE (hρ.comp f.continuous).continuousOn
      exact ⟨ρ (f y), hPositiveS y hy, fun z hz => hMin hz⟩
    · exact ⟨1, zero_lt_one, fun y hy => (hNE ⟨y, hy⟩).elim⟩
  let a := min (b / 4) (η / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have haB : 3 * a < b := by have h := min_le_left (b / 4) (η / 2); linarith
  have haη : 2 * a ≤ η := by have h := min_le_right (b / 4) (η / 2); linarith
  let R (y : Y) := ρ (f y)
  have hR : Continuous R := hρ.comp f.continuous
  let base (y : Y) := (tube.symm (f y)).1
  let normal (y : Y) := (tube.symm (f y)).2
  have hSrc {p : P} {v : V} (hv : ‖v‖ < b) : (p, v) ∈ tube.source := by
    rw [hTube]
    exact ⟨mem_univ _, mem_ball.mpr (by simpa only [dist_zero_right] using hv.trans hbr)⟩
  have hLocal (y : Y) (hy : R y < b) : f y ∈ tube.target ∧ ‖normal y‖ = R y := by
    have h := hy
    change f y ∈ ρ ⁻¹' Iio b at h
    rw [hBelow] at h
    obtain ⟨⟨p, v⟩, hv, he⟩ := h
    have hv' : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv.2
    have hs := hSrc (p := p) hv'
    refine ⟨he ▸ tube.map_source hs, ?_⟩
    change ‖(tube.symm (f y)).2‖ = ρ (f y)
    rw [← he, tube.left_inv hs, hRadius p v hv'.le]
  let weight (y : Y) := radialCutoff a (R y)
  have hWeight : Continuous weight :=
    continuous_const.max (continuous_const.min ((continuous_const.sub hR).div_const a))
  let N (y : Y) := if R y < b then weight y • normal y else 0
  have hN : Continuous N := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : R y < b
    · have hT := (tube.symm.continuousAt (hLocal y hy).1).comp f.continuous.continuousAt
      apply (hWeight.continuousAt.smul (continuous_snd.continuousAt.comp hT)).congr_of_eventuallyEq
      filter_upwards [hR.continuousAt.eventually_lt continuousAt_const hy] with z hz
      simp [N, hz, normal]
    · have hLarge : 2 * a < R y := by linarith
      apply (continuousAt_const (x := y) (y := (0 : V))).congr_of_eventuallyEq
      filter_upwards [continuousAt_const.eventually_lt hR.continuousAt hLarge] with z hz
      simp [N, weight, radialCutoff_eq_zero ha hz.le]
  obtain ⟨k, hk, hNoZero, hClose⟩ :=
    exists_nonvanishing_contDiff_approx_of_finrank_lt (hN.comp retract.continuous) hDim ha
  let new (y : Y) := k (embed y)
  let changeNormal (z : I × Y) :=
    z.1.val • (weight z.2 • (new z.2 - N z.2))
  let updated (z : I × Y) := normal z.2 + changeNormal z
  have hChange : Continuous changeNormal :=
    (continuous_subtype_val.comp continuous_fst).smul (hWeight.comp continuous_snd |>.smul
      (((hk.continuous.comp embed.continuous).sub hN).comp continuous_snd))
  have hChange_lt (z : I × Y) : ‖changeNormal z‖ < a := by
    have hSmall : ‖new z.2 - N z.2‖ < a := by
      simpa only [new, comp_apply, hRetract z.2, dist_eq_norm] using hClose (embed z.2)
    calc
      ‖changeNormal z‖ ≤ ‖weight z.2 • (new z.2 - N z.2)‖ := by
        change ‖z.1.val • (weight z.2 • (new z.2 - N z.2))‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
        exact mul_le_of_le_one_left (norm_nonneg _) z.1.property.2
      _ ≤ ‖new z.2 - N z.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _)
      _ < a := hSmall
  have hChange_zero (z : I × Y) (hz : 2 * a ≤ R z.2) : changeNormal z = 0 := by
    simp [changeNormal, weight, radialCutoff_eq_zero ha hz]
  have hUpdated {z : I × Y} (hz : R z.2 < b) : ‖updated z‖ < b := by
    by_cases hs : 2 * a ≤ R z.2
    · simpa only [updated, hChange_zero z hs, add_zero, (hLocal z.2 hz).2] using hz
    · exact (norm_add_le _ _).trans_lt (by rw [(hLocal z.2 hz).2]; linarith [hChange_lt z])
  let H (z : I × Y) :=
    if R z.2 < b then tube (base z.2, updated z) else f z.2
  have hH_reg (z : I × Y) (hz : 2 * a ≤ R z.2) : H z = f z.2 := by
    by_cases hs : R z.2 < b
    · simp only [H, ite_eq_left hs, updated, hChange_zero z hz, add_zero]
      exact tube.right_inv (hLocal z.2 hs).1
    · exact ite_eq_right hs
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : R z.2 < b
    · have hF : ContinuousAt (fun w : I × Y => f w.2) z :=
        (f.continuous.comp continuous_snd).continuousAt
      have hT : ContinuousAt (fun w : I × Y => tube.symm (f w.2)) z :=
        ContinuousAt.comp (f := fun w : I × Y => f w.2) (x := z)
          (tube.symm.continuousAt (hLocal z.2 hz).1) hF
      have hPair : ContinuousAt (fun w : I × Y => (base w.2, updated w)) z :=
        (continuous_fst.continuousAt.comp hT).prodMk
          ((continuous_snd.continuousAt.comp hT).add hChange.continuousAt)
      have hTubeAt : ContinuousAt tube (base z.2, updated z) := tube.continuousAt (hSrc (hUpdated hz))
      apply (ContinuousAt.comp (f := fun w : I × Y => (base w.2, updated w)) (x := z)
        hTubeAt hPair).congr_of_eventuallyEq
      filter_upwards [(hR.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hz] with w hw
      change R w.2 < b at hw
      exact ite_eq_left hw
    · have hl : 2 * a < R z.2 := by linarith
      apply (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
      filter_upwards [continuousAt_const.eventually_lt (hR.comp continuous_snd).continuousAt hl] with w hw
      exact hH_reg w hw.le
  have hPositive (y : Y) : 0 < ρ (H (1, y)) := by
    by_cases hy : R y < b
    · rw [show H (1, y) = tube (base y, updated (1, y)) from ite_eq_left hy,
        hRadius _ _ (hUpdated hy).le]
      apply norm_pos_iff.mpr
      by_cases haY : R y ≤ a
      · have hW : weight y = 1 := radialCutoff_eq_one ha haY
        have hNY : N y = normal y := by simp [N, hy, hW]
        have hU : updated (1, y) = new y := by
          change normal y + (1 : ℝ) • (weight y • (new y - N y)) = new y
          rw [hNY, hW, one_smul, one_smul, add_sub_cancel]
        exact hU ▸ hNoZero (embed y)
      · intro hZero
        have hNeg : normal y = -(changeNormal (1, y)) := eq_neg_of_add_eq_zero_left hZero
        have hNrm := (hLocal y hy).2
        rw [hNeg, norm_neg] at hNrm
        linarith [hChange_lt (1, y)]
    · rw [show H (1, y) = f y from ite_eq_right hy]
      exact hb.trans_le (le_of_not_gt hy)
  let g : C(Y, {w : W | 0 < ρ w}) := ⟨fun y => ⟨H (1, y), hPositive y⟩,
    (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let K : f.HomotopyRel
      ((⟨Subtype.val, continuous_subtype_val⟩ : C({w : W | 0 < ρ w}, W)).comp g) S := {
    toFun := H
    continuous_toFun := hH
    map_zero_left := by
      intro y
      by_cases hy : R y < b
      · simp only [H, ite_eq_left hy, updated, changeNormal]
        change tube (base y, normal y + (0 : ℝ) • (weight y • (new y - N y))) = f y
        rw [zero_smul, add_zero]
        exact tube.right_inv (hLocal y hy).1
      · exact ite_eq_right hy
    map_one_left := fun _ => rfl
    prop' := fun t y hy => hH_reg (t, y) (haη.trans (hSep y hy)) }
  refine ⟨g, K, fun t y hy => ite_eq_right (not_lt.mpr hy), ?_⟩
  intro t y hy
  change ρ (H (t, y)) < b
  rw [show H (t, y) = tube (base y, updated (t, y)) from ite_eq_left hy,
    hRadius _ _ (hUpdated hy).le]
  exact hUpdated hy

/-- Below the normal dimension, a map can be pushed off the core
while leaving fixed the portion with radius bounded away from zero. -/
theorem framedTube_exists_relative_push_off
    (tube : OpenPartialHomeomorph (P × V) W)
    {b r : ℝ} (hb : 0 < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (embed : C(Y, A)) (retract : C(A, Y)) (hRetract : LeftInverse retract embed)
    (hDim : Module.finrank ℝ A < Module.finrank ℝ V)
    (f : C(Y, W)) {S : Set Y} (hS : IsCompact S) (hPositiveS : ∀ y ∈ S, 0 < ρ (f y)) :
    ∃ g : C(Y, {w : W | 0 < ρ w}),
      f.HomotopicRel ((⟨Subtype.val, continuous_subtype_val⟩ : C({w : W | 0 < ρ w}, W)).comp g) S := by
  obtain ⟨g, H, _, _⟩ := framedTube_exists_supported_relative_push_off tube hb hbr hTube
    ρ hρ hRadius hBelow embed retract hRetract hDim f hS hPositiveS
  exact ⟨g, ⟨H⟩⟩

end

end Uniruledness.AbelianCover
