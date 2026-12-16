import Uniruledness.AbelianCover.ConnectingOrbitCompactParameter
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Extend the compact height profile beyond its radial
germs so its two exterior branches can reach any prescribed
height beyond the respective critical value. -/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped ContDiff Topology

noncomputable section

private def smoothRamp (s : ℝ) : ℝ := s * Real.smoothTransition s

private theorem smoothRamp_nonpos {s : ℝ} (hs : s ≤ 0) : smoothRamp s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos hs]

private theorem smoothRamp_one_le {s : ℝ} (hs : 1 ≤ s) : smoothRamp s = s := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le hs]

private theorem contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp :=
  contDiff_id.mul Real.smoothTransition.contDiff

private theorem monotone_smoothRamp : Monotone smoothRamp := by
  have hEqual : smoothRamp = fun s => max s 0 * Real.smoothTransition s := by
    funext s
    by_cases hs : s ≤ 0
    · simp [smoothRamp, Real.smoothTransition.zero_of_nonpos hs]
    · simp [smoothRamp, max_eq_left (le_of_not_ge hs)]
  rw [hEqual]
  exact (monotone_id.max monotone_const).mul Real.smoothTransition.monotone
    (fun _ => le_max_right _ _) Real.smoothTransition.nonneg

/-- Keep the quadratic radial germs on the central interval,
and add decreasing tails on the two exterior branches. -/
def extendedConnectingOrbitHeight (a b δ s : ℝ) : ℝ :=
  connectingOrbitCompactHeight a b s + smoothRamp (-s - δ) - smoothRamp (s - 1 - δ)

theorem contDiff_extendedConnectingOrbitHeight {a b : ℝ} (hab : a ≤ b) (δ : ℝ) :
    ContDiff ℝ ∞ (extendedConnectingOrbitHeight a b δ) :=
  ((contDiff_connectingOrbitCompactHeight hab).add
    (contDiff_smoothRamp.comp (contDiff_id.neg.sub contDiff_const))).sub
      (contDiff_smoothRamp.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))

theorem extendedConnectingOrbitHeight_eq_compact {a b δ s : ℝ}
    (hs : s ∈ Icc (-δ) (1 + δ)) :
    extendedConnectingOrbitHeight a b δ s = connectingOrbitCompactHeight a b s := by
  unfold extendedConnectingOrbitHeight
  rw [smoothRamp_nonpos (by linarith [hs.1]), smoothRamp_nonpos (by linarith [hs.2]),
    add_zero, sub_zero]

/-- Reversing the parameter and negating height exchanges
the roles of the two critical values. -/
theorem extendedConnectingOrbitHeight_reflect {a b : ℝ} (hab : a ≤ b) (δ s : ℝ) :
    extendedConnectingOrbitHeight (-b) (-a) δ (1 - s) = -extendedConnectingOrbitHeight a b δ s := by
  have hR : connectingOrbitInitialRadius (-b) (-a) (1 - s) =
      connectingOrbitTerminalRadius a b s := by
    unfold connectingOrbitTerminalRadius connectingOrbitInitialRadius
    rw [show -a - -b = b - a by ring]
  unfold extendedConnectingOrbitHeight
  rw [connectingOrbitCompactHeight_initial (neg_le_neg hab), connectingOrbitCompactHeight_terminal hab, hR]
  rw [show -(1 - s) - δ = s - 1 - δ by ring, show 1 - s - 1 - δ = -s - δ by ring]
  ring

theorem deriv_extendedConnectingOrbitHeight_neg {a b δ s : ℝ} (hab : a < b)
    (hs : s < 0 ∨ 1 < s) : deriv (extendedConnectingOrbitHeight a b δ) s < 0 := by
  have hDer : ∀ t : ℝ, 0 ≤ deriv smoothRamp t :=
    fun _ => monotone_smoothRamp.deriv_nonneg
  have hLeft := (contDiff_smoothRamp.differentiable (by simp) (-s - δ)).hasDerivAt.comp s
    ((hasDerivAt_id s).neg.sub_const δ)
  have hRight := (contDiff_smoothRamp.differentiable (by simp) (s - 1 - δ)).hasDerivAt.comp s
    (((hasDerivAt_id s).sub_const 1).sub_const δ)
  have hBase := (contDiff_connectingOrbitCompactHeight hab.le).differentiable (by simp) s
  have h := ((hBase.hasDerivAt.add hLeft).sub hRight).deriv
  change deriv (extendedConnectingOrbitHeight a b δ) s =
    deriv (connectingOrbitCompactHeight a b) s + deriv smoothRamp (-s - δ) * -(1 : ℝ) -
      deriv smoothRamp (s - 1 - δ) * 1 at h
  rw [h]
  linarith [deriv_connectingOrbitCompactHeight_neg hab hs, hDer (-s - δ), hDer (s - 1 - δ)]

/-- The extended profile keeps precisely its two critical
parameters. -/
theorem deriv_extendedConnectingOrbitHeight_eq_zero_iff {a b δ : ℝ} (hab : a < b)
    (hδ : 0 < δ) (s : ℝ) : deriv (extendedConnectingOrbitHeight a b δ) s = 0 ↔ s = 0 ∨ s = 1 := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have hS : s ∈ Ioo (-δ) (1 + δ) :=
      ⟨(neg_lt_zero.mpr hδ).trans_le hs.1, hs.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    have he : extendedConnectingOrbitHeight a b δ =ᶠ[𝓝 s] connectingOrbitCompactHeight a b :=
      (isOpen_Ioo.eventually_mem hS).mono (fun _ ht =>
        extendedConnectingOrbitHeight_eq_compact (Ioo_subset_Icc_self ht))
    rw [he.deriv_eq]
    exact deriv_connectingOrbitCompactHeight_eq_zero_iff hab s
  · have hExt : s < 0 ∨ 1 < s := by
      rcases lt_or_ge s 0 with hn | hn
      · exact Or.inl hn
      · exact Or.inr (lt_of_not_ge (fun h => hs ⟨hn, h⟩))
    refine ⟨fun h => ((deriv_extendedConnectingOrbitHeight_neg hab hExt).ne h).elim, ?_⟩
    rintro (rfl | rfl)
    · exact (hs ⟨le_rfl, zero_le_one⟩).elim
    · exact (hs ⟨zero_le_one, le_rfl⟩).elim

theorem strictAntiOn_extendedConnectingOrbitHeight_left {a b : ℝ} (hab : a < b) (δ : ℝ) :
    StrictAntiOn (extendedConnectingOrbitHeight a b δ) (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _) (contDiff_extendedConnectingOrbitHeight hab.le δ).continuous.continuousOn
  intro s hs
  rw [interior_Iic] at hs
  exact deriv_extendedConnectingOrbitHeight_neg hab (Or.inl hs)

theorem strictAntiOn_extendedConnectingOrbitHeight_right {a b : ℝ} (hab : a < b) (δ : ℝ) :
    StrictAntiOn (extendedConnectingOrbitHeight a b δ) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (contDiff_extendedConnectingOrbitHeight hab.le δ).continuous.continuousOn
  intro s hs
  rw [interior_Ici] at hs
  exact deriv_extendedConnectingOrbitHeight_neg hab (Or.inr hs)

/-- Each height above the lower critical value is attained on
the left decreasing extension. -/
theorem exists_extendedConnectingOrbitHeight_left {a b δ c : ℝ} (hab : a < b)
    (hδ : 0 ≤ δ) (hc : a < c) :
    ∃ s < 0, extendedConnectingOrbitHeight a b δ s = c := by
  let K := max 1 (c - a + 1)
  let l := -δ - K
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : c - a + 1 ≤ K := le_max_right _ _
  have hl : l < 0 := by dsimp [l]; linarith
  have hLeft : -l - δ = K := by dsimp [l]; ring
  have hRight : l - 1 - δ ≤ 0 := by linarith
  have har : a ≤ connectingOrbitCompactHeight a b l := by
    rw [connectingOrbitCompactHeight_initial hab.le]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hZ : extendedConnectingOrbitHeight a b δ 0 = a := by
    rw [extendedConnectingOrbitHeight_eq_compact ⟨by linarith, by linarith⟩,
      connectingOrbitCompactHeight_zero]
  have hL : c < extendedConnectingOrbitHeight a b δ l := by
    unfold extendedConnectingOrbitHeight
    rw [hLeft, smoothRamp_one_le hK, smoothRamp_nonpos hRight, sub_zero]
    linarith
  have hC := (contDiff_extendedConnectingOrbitHeight hab.le δ).continuous
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hl.le hC.continuousOn
    ⟨by rw [hZ]; exact hc.le, hL.le⟩
  exact ⟨s, lt_of_le_of_ne hs.2 (fun he₀ => hc.ne (hZ.symm.trans (he₀ ▸ he))), he⟩

/-- Each height below the upper critical value is attained on
the right decreasing extension. -/
theorem exists_extendedConnectingOrbitHeight_right {a b δ c : ℝ} (hab : a < b)
    (hδ : 0 ≤ δ) (hc : c < b) :
    ∃ s > 1, extendedConnectingOrbitHeight a b δ s = c := by
  let K := max 1 (b - c + 1)
  let u := 1 + δ + K
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : b - c + 1 ≤ K := le_max_right _ _
  have hu : 1 < u := by dsimp [u]; linarith
  have hLeft : -u - δ ≤ 0 := by linarith
  have hRight : u - 1 - δ = K := by dsimp [u]; ring
  have hbr : connectingOrbitCompactHeight a b u ≤ b := by
    rw [connectingOrbitCompactHeight_terminal hab.le]
    exact sub_le_self _ (sq_nonneg _)
  have hO : extendedConnectingOrbitHeight a b δ 1 = b := by
    rw [extendedConnectingOrbitHeight_eq_compact ⟨by linarith, by linarith⟩,
      connectingOrbitCompactHeight_one]
  have hU : extendedConnectingOrbitHeight a b δ u < c := by
    unfold extendedConnectingOrbitHeight
    rw [smoothRamp_nonpos hLeft, hRight, smoothRamp_one_le hK, add_zero]
    linarith
  have hC := (contDiff_extendedConnectingOrbitHeight hab.le δ).continuous
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hu.le hC.continuousOn
    ⟨hU.le, by rw [hO]; exact hc.le⟩
  exact ⟨s, lt_of_le_of_ne hs.1 (fun he₁ => hc.ne ((he₁.symm ▸ he).symm.trans hO)), he⟩

end

end Uniruledness.AbelianCover
