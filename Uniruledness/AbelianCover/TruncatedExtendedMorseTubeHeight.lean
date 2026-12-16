import Uniruledness.AbelianCover.ExtendedConnectingOrbitHeight

/-! Truncate the outer branches just past the opposite
critical heights so the total height range approaches the
critical height gap. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff

noncomputable section

set_option maxHeartbeats 4000000 in
/-- Cut the two decreasing ends of the extended profile
at prescribed heights, retaining both critical parameters. -/
theorem exists_truncated_extended_morse_height_interval
    {a b δ l u η : ℝ} (hab : a < b) (hδ : 0 ≤ δ) (hl : l < 0) (hu : 1 < u)
    (hη : 0 < η) :
    let H := extendedConnectingOrbitHeight a b δ
    b + η < H l → H u < a - η →
      ∃ l' ∈ Ioo l 0, ∃ u' ∈ Ioo 1 u,
        H l' = b + η ∧ H u' = a - η ∧ MapsTo H (Icc l' u') (Icc (a - η) (b + η)) := by
  dsimp only
  intro hL hU
  let H := extendedConnectingOrbitHeight a b δ
  have hp : H 0 = a := by
    rw [show H 0 = connectingOrbitCompactHeight a b 0 from
      extendedConnectingOrbitHeight_eq_compact ⟨by linarith, by linarith⟩,
      connectingOrbitCompactHeight_zero]
  have hq : H 1 = b := by
    rw [show H 1 = connectingOrbitCompactHeight a b 1 from
      extendedConnectingOrbitHeight_eq_compact ⟨by linarith, by linarith⟩,
      connectingOrbitCompactHeight_one]
  have hCont := (contDiff_extendedConnectingOrbitHeight hab.le δ).continuous
  have hLeftHi : H 0 < b + η := by rw [hp]; linarith
  have hRightLo : a - η < H 1 := by rw [hq]; linarith
  obtain ⟨l', hl', hL'⟩ := intermediate_value_Icc' hl.le hCont.continuousOn ⟨hLeftHi.le, hL.le⟩
  obtain ⟨u', hu', hU'⟩ := intermediate_value_Icc' hu.le hCont.continuousOn ⟨hU.le, hRightLo.le⟩
  have hl'I : l' ∈ Ioo l 0 := by
    refine ⟨lt_of_le_of_ne hl'.1 (fun he => hL.ne (he.symm ▸ hL').symm),
      lt_of_le_of_ne hl'.2 (fun he => hLeftHi.ne (he ▸ hL'))⟩
  have hu'I : u' ∈ Ioo 1 u := by
    refine ⟨lt_of_le_of_ne hu'.1 (fun he => hRightLo.ne (he.symm ▸ hU').symm),
      lt_of_le_of_ne hu'.2 (fun he => hU.ne (he ▸ hU'))⟩
  have hAntiL := (strictAntiOn_extendedConnectingOrbitHeight_left hab δ).antitoneOn
  have hAntiR := (strictAntiOn_extendedConnectingOrbitHeight_right hab δ).antitoneOn
  have hMidL : a - η ≤ a := sub_le_self _ hη.le
  have hMidR : b ≤ b + η := le_add_of_nonneg_right hη.le
  refine ⟨l', hl'I, u', hu'I, hL', hU', ?_⟩
  intro s hs
  by_cases h₀ : s < 0
  · have hUp := hAntiL (mem_Iic.mpr hl'I.2.le) (mem_Iic.mpr h₀.le) hs.1
    have hLo := hAntiL (mem_Iic.mpr h₀.le) (mem_Iic.mpr le_rfl) h₀.le
    rw [hL'] at hUp
    change H 0 ≤ H s at hLo
    rw [hp] at hLo
    exact ⟨hMidL.trans hLo, hUp⟩
  by_cases h₁ : 1 < s
  · have hUp := hAntiR (mem_Ici.mpr le_rfl) (mem_Ici.mpr h₁.le) h₁.le
    have hLo := hAntiR (mem_Ici.mpr h₁.le) (mem_Ici.mpr hu'I.1.le) hs.2
    change H s ≤ H 1 at hUp
    rw [hq] at hUp
    rw [hU'] at hLo
    exact ⟨hLo, hUp.trans hMidR⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt h₀, le_of_not_gt h₁⟩
  change H s ∈ Icc (a - η) (b + η)
  rw [show H s = connectingOrbitCompactHeight a b s from
    extendedConnectingOrbitHeight_eq_compact ⟨(neg_nonpos.mpr hδ).trans hsI.1,
      hsI.2.trans (le_add_of_nonneg_right hδ)⟩]
  constructor
  · rw [connectingOrbitCompactHeight_initial hab.le]
    exact hMidL.trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [connectingOrbitCompactHeight_terminal hab.le]
    exact (sub_le_self _ (sq_nonneg _)).trans hMidR

end

end Uniruledness.AbelianCover
