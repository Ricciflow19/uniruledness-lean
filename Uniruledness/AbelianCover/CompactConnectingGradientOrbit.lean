import Uniruledness.AbelianCover.SmoothCompactMorseConnectingOrbit
import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility

/-! Compactify an actual gradient-like connecting
trajectory using its matching Morse charts. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M E V E' V' : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 6500000 in
/-- An actual gradient-like orbit with two Morse limits
has a smooth injective compact arc parametrization. Near
each endpoint the extended arc has the explicit radial
parametrization in the corresponding Morse chart. -/
theorem exists_compact_connecting_gradient_orbit
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {x p q : M} (hX : f x ∈ Ioo (f p) (f q))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q))
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hci₀ : ContMDiffOn (Model (E × V)) (Model D) ∞ c₀.symm c₀.target)
    (hci₁ : ContMDiffOn (Model (E' × V')) (Model D) ∞ c₁.symm c₁.target)
    (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (hHeight₀ : ∀ y ∈ c₀.source, f y = f p + quadraticMorseFunction (c₀ y))
    (hHeight₁ : ∀ y ∈ c₁.source, f y = f q + quadraticMorseFunction (c₁ y))
    {U₀ U₁ : Set M} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hpU : p ∈ U₀) (hqU : q ∈ U₁)
    (hSub₀ : U₀ ⊆ c₀.source) (hSub₁ : U₁ ⊆ c₁.source)
    (hMatch₀ : ∀ y ∈ U₀, W y = morseChartGradientField c₀ y)
    (hMatch₁ : ∀ y ∈ U₁, W y = morseChartGradientField c₁ y) :
    ∃ (Γ : ℝ → M) (v : V) (w : E'), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ InjOn Γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt R (Model D) ∞ Γ s) ∧ Γ 0 = p ∧ Γ 1 = q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, f (Γ s) = connectingOrbitCompactHeight (f p) (f q) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, Γ s = Φ (x, t)) ∧
      (Γ =ᶠ[𝓝 0] fun s => c₀.symm (0, connectingOrbitInitialRadius (f p) (f q) s • v)) ∧
      (Γ =ᶠ[𝓝 1] fun s => c₁.symm (connectingOrbitTerminalRadius (f p) (f q) s • w, 0)) := by
  have hOrder := hX.1.trans hX.2
  have hp := hSub₀ hpU
  have hq := hSub₁ hqU
  have hneP : x ≠ p := fun h => hX.1.ne ((congrArg f h).symm)
  have hneQ : x ≠ q := fun h => hX.2.ne (congrArg f h)
  have hModel₀ := morseGradientFlow_eq_quadratic_in_chart_interval c₀ hci₀ W hW Φ hZero hFlow hMatch₀
  have hModel₁ := morseGradientFlow_eq_quadratic_in_chart_interval c₁ hci₁ W hW Φ hZero hFlow hMatch₁
  obtain ⟨ρ₀, v, hρ₀, hv, hEnd₀⟩ :=
    exists_morse_connecting_orbit_positive_radial_end c₀ Φ hZero hAdd hU₀ hSub₀ hModel₀ hpU hp₀ hP hneP
  obtain ⟨ρ₁, w, hρ₁, hw, hEnd₁⟩ :=
    exists_morse_connecting_orbit_negative_radial_end c₁ Φ hZero hAdd hU₁ hSub₁ hModel₁ hqU hq₀ hQ hneQ
  obtain ⟨τ, γ, _, hγ, _, hγOrbit, hγInv⟩ :=
    exists_smooth_connecting_orbit_height_parametrization f hf W Φ hΦ x p q hFlow hNonneg hPos hP hQ
  have hRadial₀ (r : ℝ) (hr : r ∈ Ioo 0 ρ₀) (hIn : f p + r ^ 2 ∈ Ioo (f p) (f q)) :
      γ (f p + r ^ 2) = c₀.symm (0, r • v) := by
    obtain ⟨hTarget, t, hPoint⟩ := hEnd₀ r hr
    have hVal : f (Φ (x, t)) = f p + r ^ 2 := by
      rw [hPoint, hHeight₀ _ (c₀.map_target hTarget), c₀.right_inv hTarget]
      simp [quadraticMorseFunction, norm_smul, hv, Real.norm_of_nonneg hr.1.le]
    have he := (hγInv t (hVal.symm ▸ hIn)).2
    rw [hVal] at he
    exact he.trans hPoint
  have hRadial₁ (r : ℝ) (hr : r ∈ Ioo 0 ρ₁) (hIn : f q - r ^ 2 ∈ Ioo (f p) (f q)) :
      γ (f q - r ^ 2) = c₁.symm (r • w, 0) := by
    obtain ⟨hTarget, t, hPoint⟩ := hEnd₁ r hr
    have hVal : f (Φ (x, t)) = f q - r ^ 2 := by
      rw [hPoint, hHeight₁ _ (c₁.map_target hTarget), c₁.right_inv hTarget]
      simp [quadraticMorseFunction, norm_smul, hw, Real.norm_of_nonneg hr.1.le, sub_eq_add_neg]
    have he := (hγInv t (hVal.symm ▸ hIn)).2
    rw [hVal] at he
    exact he.trans hPoint
  obtain ⟨Γ, hInj, hSm, hΓ₀, hΓ₁, hΓHeight, hCore, he₀, he₁⟩ :=
    exists_smooth_compact_morse_connecting_orbit f hOrder c₀ c₁ hci₀ hci₁ hp hq hp₀ hq₀
      v w hρ₀ hρ₁ γ hγ (fun r hr => (hγOrbit r hr).2) hRadial₀ hRadial₁
  refine ⟨Γ, v, w, hv, hw, hInj, hSm, hΓ₀, hΓ₁, hΓHeight, ?_, he₀, he₁⟩
  intro s hs
  exact ⟨τ _, (hCore s hs).trans ((hγOrbit _ (connectingOrbitCompactHeight_between hOrder hs)).1)⟩

end

end Uniruledness.AbelianCover
