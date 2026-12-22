import Uniruledness.AbelianCover.ConnectingOrbitCompactParameter
import Uniruledness.AbelianCover.ConnectingOrbitHeightParametrization
import Uniruledness.AbelianCover.MorseConnectingOrbitRadialEnds

/-! A connecting trajectory compactifies smoothly by
adjoining its two critical points in radial coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M E V E' V' : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 4700000 in
/-- A trajectory parametrized by height in the regular
interval, with radial Morse coordinates at each end,
extends to a smooth injective curve on the closed interval. -/
theorem exists_smooth_compact_morse_connecting_orbit
    (f : M → ℝ) {p q : M} (hOrder : f p < f q)
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hci₀ : ContMDiffOn (Model (E × V)) (Model D) ∞ c₀.symm c₀.target)
    (hci₁ : ContMDiffOn (Model (E' × V')) (Model D) ∞ c₁.symm c₁.target)
    (hp : p ∈ c₀.source) (hq : q ∈ c₁.source) (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (v : V) (w : E') {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    (γ : ℝ → M) (hγ : ContMDiffOn R (Model D) ∞ γ (Ioo (f p) (f q)))
    (hγHeight : ∀ t ∈ Ioo (f p) (f q), f (γ t) = t)
    (hRadial₀ : ∀ r ∈ Ioo 0 ρ₀, f p + r ^ 2 ∈ Ioo (f p) (f q) →
      γ (f p + r ^ 2) = c₀.symm (0, r • v))
    (hRadial₁ : ∀ r ∈ Ioo 0 ρ₁, f q - r ^ 2 ∈ Ioo (f p) (f q) →
      γ (f q - r ^ 2) = c₁.symm (r • w, 0)) :
    ∃ Γ : ℝ → M, InjOn Γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt R (Model D) ∞ Γ s) ∧ Γ 0 = p ∧ Γ 1 = q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, f (Γ s) = connectingOrbitCompactHeight (f p) (f q) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, Γ s = γ (connectingOrbitCompactHeight (f p) (f q) s)) ∧
      (Γ =ᶠ[𝓝 0] fun s => c₀.symm (0, connectingOrbitInitialRadius (f p) (f q) s • v)) ∧
      (Γ =ᶠ[𝓝 1] fun s => c₁.symm (connectingOrbitTerminalRadius (f p) (f q) s • w, 0)) := by
  classical
  let H := connectingOrbitCompactHeight (f p) (f q)
  let A := connectingOrbitInitialRadius (f p) (f q)
  let B := connectingOrbitTerminalRadius (f p) (f q)
  let C₀ (s : ℝ) : E × V := (0, A s • v)
  let C₁ (s : ℝ) : E' × V' := (B s • w, 0)
  let Γ (s : ℝ) := if s ≤ 0 then c₀.symm (C₀ s)
    else if 1 ≤ s then c₁.symm (C₁ s) else γ (H s)
  have hΓCore (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : Γ s = γ (H s) :=
    by simp [Γ, hs.1.not_ge, hs.2.not_ge]
  have hA₀ : A 0 = 0 := connectingOrbitInitialRadius_zero _ _
  have hB₁ : B 1 = 0 := connectingOrbitTerminalRadius_one _ _
  have hC₀ : C₀ 0 = 0 := by simp [C₀, hA₀]
  have hC₁ : C₁ 1 = 0 := by simp [C₁, hB₁]
  have hΓ₀ : Γ 0 = p := by
    rw [show Γ 0 = c₀.symm (C₀ 0) from ite_eq_left le_rfl, hC₀, ← hp₀, c₀.left_inv hp]
  have hΓ₁ : Γ 1 = q := by
    rw [show Γ 1 = c₁.symm (C₁ 1) from by simp [Γ], hC₁, ← hq₀, c₁.left_inv hq]
  have hA : ContDiff ℝ ∞ A := contDiff_connectingOrbitInitialRadius _ _
  have hB : ContDiff ℝ ∞ B := contDiff_connectingOrbitTerminalRadius _ _
  have hNear₀ : ∀ᶠ s in 𝓝 (0 : ℝ), A s < ρ₀ := by
    have hOpen : IsOpen {s | A s < ρ₀} := isOpen_lt hA.continuous continuous_const
    exact hOpen.eventually_mem (by simpa only [mem_setOf_eq, hA₀] using hρ₀)
  have hNear₁ : ∀ᶠ s in 𝓝 (1 : ℝ), B s < ρ₁ := by
    have hOpen : IsOpen {s | B s < ρ₁} := isOpen_lt hB.continuous continuous_const
    exact hOpen.eventually_mem (by simpa only [mem_setOf_eq, hB₁] using hρ₁)
  have he₀ : Γ =ᶠ[𝓝 0] fun s => c₀.symm (C₀ s) := by
    filter_upwards [hNear₀, Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs h₁
    by_cases h₀ : s ≤ 0
    · exact ite_eq_left h₀
    · have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge h₀, h₁⟩
      rw [hΓCore s hsI]
      have hIn : H s ∈ Ioo (f p) (f q) := connectingOrbitCompactHeight_between hOrder hsI
      have hEq : H s = f p + A s ^ 2 := connectingOrbitCompactHeight_initial hOrder.le s
      rw [hEq] at hIn ⊢
      exact hRadial₀ _ ⟨connectingOrbitInitialRadius_pos hOrder hsI.1, hs⟩ hIn
  have he₁ : Γ =ᶠ[𝓝 1] fun s => c₁.symm (C₁ s) := by
    filter_upwards [hNear₁, Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs h₀
    by_cases h₁ : 1 ≤ s
    · change (if s ≤ 0 then _ else if 1 ≤ s then _ else _) = _
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁]
    · have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨h₀, lt_of_not_ge h₁⟩
      rw [hΓCore s hsI]
      have hIn : H s ∈ Ioo (f p) (f q) := connectingOrbitCompactHeight_between hOrder hsI
      have hEq : H s = f q - B s ^ 2 := connectingOrbitCompactHeight_terminal hOrder.le s
      rw [hEq] at hIn ⊢
      exact hRadial₁ _ ⟨connectingOrbitTerminalRadius_pos hOrder hsI.2, hs⟩ hIn
  have hHSm : ContMDiff R R ∞ H := (contDiff_connectingOrbitCompactHeight hOrder.le).contMDiff
  have hPart₀ {s : ℝ} (hs : s = 0) : ContMDiffAt R (Model D) ∞ Γ s := by
    subst s
    have hSm : ContDiff ℝ ∞ C₀ := contDiff_const.prodMk (hA.smul contDiff_const)
    have hIn : C₀ 0 ∈ c₀.target := by rw [hC₀, ← hp₀]; exact c₀.map_source hp
    exact ((hci₀.contMDiffAt (c₀.open_target.mem_nhds hIn)).comp 0
      hSm.contMDiff.contMDiffAt).congr_of_eventuallyEq he₀
  have hPart₁ {s : ℝ} (hs : s = 1) : ContMDiffAt R (Model D) ∞ Γ s := by
    subst s
    have hSm : ContDiff ℝ ∞ C₁ := (hB.smul contDiff_const).prodMk contDiff_const
    have hIn : C₁ 1 ∈ c₁.target := by rw [hC₁, ← hq₀]; exact c₁.map_source hq
    exact ((hci₁.contMDiffAt (c₁.open_target.mem_nhds hIn)).comp 1
      hSm.contMDiff.contMDiffAt).congr_of_eventuallyEq he₁
  have hHeight (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : f (Γ s) = H s := by
    rcases hs.1.eq_or_lt with (rfl | h₀)
    · rw [hΓ₀]
      exact (connectingOrbitCompactHeight_zero _ _).symm
    rcases hs.2.eq_or_lt with (rfl | h₁)
    · rw [hΓ₁]
      exact (connectingOrbitCompactHeight_one _ _).symm
    · rw [hΓCore s ⟨h₀, h₁⟩]
      exact hγHeight _ (connectingOrbitCompactHeight_between hOrder ⟨h₀, h₁⟩)
  refine ⟨Γ, ?_, ?_, hΓ₀, hΓ₁, hHeight, hΓCore, he₀, he₁⟩
  · intro s hs t ht he
    exact (strictMonoOn_connectingOrbitCompactHeight hOrder).injOn hs ht
      ((hHeight s hs).symm.trans ((congrArg f he).trans (hHeight t ht)))
  · intro s hs
    rcases hs.1.eq_or_lt with (h₀ | h₀)
    · exact hPart₀ h₀.symm
    rcases hs.2.eq_or_lt with (h₁ | h₁)
    · exact hPart₁ h₁
    · have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨h₀, h₁⟩
      have hIn := connectingOrbitCompactHeight_between hOrder hsI
      have he : Γ =ᶠ[𝓝 s] γ ∘ H :=
        (isOpen_Ioo.eventually_mem hsI).mono hΓCore
      exact ((hγ.contMDiffAt (isOpen_Ioo.mem_nhds hIn)).comp s hHSm.contMDiffAt).congr_of_eventuallyEq he

end

end Uniruledness.AbelianCover
