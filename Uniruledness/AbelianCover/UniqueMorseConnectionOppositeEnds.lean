import Uniruledness.AbelianCover.OppositeConnectingOrbitEscape
import Uniruledness.AbelianCover.OppositeMorseRadialBranches
import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility

/-! Opposite radial continuations of a unique Morse
connection run past the two critical heights. -/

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

set_option maxHeartbeats 4800000 in
/-- If the reference level contains just one connecting
point, the opposite outgoing branch passes above the
upper critical height. The opposite incoming branch
passes below the lower critical height. -/
theorem exists_escaping_opposite_radial_ends_of_unique_morse_connection
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {x p q : M} (hx : f x ∈ Ioo (f p) (f q))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q))
    (hUnique : ∀ z, f z = f x → Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    (hUpper : ∀ z, f z ∈ Ioc (f p) (f q) → mfderiv (Model D) R f z (W z) = 0 → z = q)
    (hLower : ∀ z, f z ∈ Ico (f p) (f q) → mfderiv (Model D) R f z (W z) = 0 → z = p)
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
    ∃ (y₀ y₁ : M) (s₀ s₁ r₀ r₁ : ℝ) (v : V) (w : E'),
      0 < r₀ ∧ 0 < r₁ ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      y₀ = c₀.symm (0, -(r₀ • v)) ∧ Φ (x, s₀) = c₀.symm (0, r₀ • v) ∧
      y₁ = c₁.symm (-(r₁ • w), 0) ∧ Φ (x, s₁) = c₁.symm (r₁ • w, 0) ∧
      (Tendsto (fun t => Φ (y₀, t)) atBot (𝓝 p)) ∧
      (Tendsto (fun t => Φ (y₁, t)) atTop (𝓝 q)) ∧
      (∃ t ≥ 0, f q < f (Φ (y₀, t))) ∧ (∃ t ≤ 0, f (Φ (y₁, t)) < f p) ∧
      (∀ d ∈ Ioo 0 r₀,
        ((0 : E), d • v) ∈ c₀.target ∧ ((0 : E), -(d • v)) ∈ c₀.target ∧
        (∃ t, Φ (x, t) = c₀.symm (0, d • v)) ∧ ∃ t, Φ (y₀, t) = c₀.symm (0, -(d • v))) ∧
      ∀ d ∈ Ioo 0 r₁,
        (d • w, (0 : V')) ∈ c₁.target ∧ (-(d • w), (0 : V')) ∈ c₁.target ∧
        (∃ t, Φ (x, t) = c₁.symm (d • w, 0)) ∧ ∃ t, Φ (y₁, t) = c₁.symm (-(d • w), 0) := by
  have hpq := hx.1.trans hx.2
  have hneP : x ≠ p := fun h => hx.1.ne (congrArg f h).symm
  have hneQ : x ≠ q := fun h => hx.2.ne (congrArg f h)
  have hModel₀ := morseGradientFlow_eq_quadratic_in_chart_interval c₀ hci₀ W hW Φ hZero hFlow hMatch₀
  have hModel₁ := morseGradientFlow_eq_quadratic_in_chart_interval c₁ hci₁ W hW Φ hZero hFlow hMatch₁
  obtain ⟨y₀, s₀, r₀, v, hr₀, hv, hy₀, hLevel₀, hDiff₀, hRad₀, hOrig₀, hLim₀, hRadial₀⟩ :=
    exists_opposite_positive_morse_radial_branch f c₀ Φ hZero hAdd hU₀ hSub₀ hModel₀ hpU hp₀ hHeight₀ hpq hP hneP
  obtain ⟨y₁, s₁, r₁, w, hr₁, hw, hy₁, hLevel₁, hDiff₁, hRad₁, hOrig₁, hLim₁, hRadial₁⟩ :=
    exists_opposite_negative_morse_radial_branch f c₁ Φ hZero hAdd hU₁ hSub₁ hModel₁ hqU hq₀ hHeight₁ hpq hQ hneQ
  have hEscape₀ := (opposite_connecting_orbit_escapes f hf W Φ hΦ hZero hFlow hAdd hNonneg
    hCompact hx hPos hUnique hUpper hLower hy₀ hLevel₀ hDiff₀).1 hLim₀
  have hEscape₁ := (opposite_connecting_orbit_escapes f hf W Φ hΦ hZero hFlow hAdd hNonneg
    hCompact hx hPos hUnique hUpper hLower hy₁ hLevel₁ hDiff₁).2 hLim₁
  exact ⟨y₀, y₁, s₀, s₁, r₀, r₁, v, w, hr₀, hr₁, hv, hw, hRad₀, hOrig₀, hRad₁, hOrig₁, hLim₀, hLim₁,
    hEscape₀, hEscape₁, hRadial₀, hRadial₁⟩

end

end Uniruledness.AbelianCover
