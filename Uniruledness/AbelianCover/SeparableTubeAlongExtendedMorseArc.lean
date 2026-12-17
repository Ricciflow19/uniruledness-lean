import Uniruledness.AbelianCover.SeparableTransverseOrbitBranchTube
import Uniruledness.AbelianCover.TwoChartMorseTubeGluing
import Uniruledness.AbelianCover.ConnectingOrbitParameterCharts
import Uniruledness.AbelianCover.ExtendedConnectingOrbitHeight

/-! Extend a separable tube about a central Morse arc
along both regular exterior branches. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ
private abbrev J := Model (ℝ × Z)

set_option maxHeartbeats 7100000 in
/-- A separable chart along the compact middle arc that
agrees with the extended axis near both critical parameters
extends over the whole arc with a uniform transverse radius. -/
theorem exists_separable_tube_along_extended_morse_arc
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {a b : ℝ} (hab : a < b) (δ : ℝ)
    {l u : ℝ} (hl : l < 0) (hu : 1 < u)
    (Γ : ℝ → M) (hΓ : InjOn Γ (Icc l u)) (y₀ y₁ : M)
    (hL : ∀ s ∈ Ico l 0, ∃ t, Γ s = Φ (y₀, t))
    (hR : ∀ s ∈ Ioc 1 u, ∃ t, Γ s = Φ (y₁, t))
    (hSlope : ∀ s ∈ Icc l u, s ≠ 0 → s ≠ 1 → (0 : ℝ) < mfderiv (Model D) R f (Γ s) (W (Γ s)))
    (hLevel : ∀ s ∈ Icc l u, f (Γ s) = extendedConnectingOrbitHeight a b δ s)
    (Q : Z → ℝ) (hQ : ContDiff ℝ ∞ Q) (hQ₀ : Q 0 = 0)
    (T : OpenPartialHomeomorph (ℝ × Z) M)
    (hT : ContMDiffOn (J (Z := Z)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (J (Z := Z)) ∞ T.symm T.target)
    (hHeightT : ∀ z ∈ T.source, f (T z) = extendedConnectingOrbitHeight a b δ z.1 + Q z.2)
    (hTC : ∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s)
    (hTC₀ : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s)
    (hTC₁ : ∀ᶠ s in 𝓝 (1 : ℝ), (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s) :
    ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (ℝ × Z) M),
      0 < r ∧ IsOpen U ∧ Icc l u ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (J (Z := Z)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (J (Z := Z)) ∞ S.symm S.target ∧
      (∀ s ∈ Icc l u, S (s, 0) = Γ s) ∧
      (∀ z ∈ S.source, f (S z) = extendedConnectingOrbitHeight a b δ z.1 + Q z.2) ∧
      (S : ℝ × Z → M) =ᶠ[𝓝 ((1 : ℝ), 0)] T := by
  let H := extendedConnectingOrbitHeight a b δ
  have hH : ContDiff ℝ ∞ H := contDiff_extendedConnectingOrbitHeight hab.le δ
  obtain ⟨G₀, hG₀Src, _, hG₀Eq, hG₀, hGi₀⟩ := exists_smooth_scalar_chart_on_of_injOn_deriv_ne_zero
    H hH isOpen_Iio ((strictAntiOn_extendedConnectingOrbitHeight_left hab δ).injOn.mono Iio_subset_Iic_self)
    (fun _ hs => (deriv_extendedConnectingOrbitHeight_neg hab (Or.inl hs)).ne)
  obtain ⟨G₁, hG₁Src, _, hG₁Eq, hG₁, hGi₁⟩ := exists_smooth_scalar_chart_on_of_injOn_deriv_ne_zero
    H hH isOpen_Ioi ((strictAntiOn_extendedConnectingOrbitHeight_right hab δ).injOn.mono Ioi_subset_Ici_self)
    (fun _ hs => (deriv_extendedConnectingOrbitHeight_neg hab (Or.inr hs)).ne)
  obtain ⟨ε₀, hε₀, hNear₀⟩ := Metric.mem_nhds_iff.mp hTC₀
  obtain ⟨ε₁, hε₁, hNear₁⟩ := Metric.mem_nhds_iff.mp hTC₁
  let c₀ := max (l / 2) (-ε₀ / 2)
  let c₁ := min ((1 + u) / 2) (1 + ε₁ / 2)
  have hc₀ : c₀ < 0 := max_lt (by linarith) (by linarith)
  have hc₁ : 1 < c₁ := lt_min (by linarith) (by linarith)
  have hlc : l < c₀ := (by linarith : l < l / 2).trans_le (le_max_left _ _)
  have hcu : c₁ < u := (min_le_left _ _).trans_lt (by linarith)
  have hc₀Lower : -ε₀ / 2 ≤ c₀ := le_max_right _ _
  have hc₁Upper : c₁ ≤ 1 + ε₁ / 2 := min_le_right _ _
  have hBall₀ (s : ℝ) (hs : s ∈ Icc c₀ 0) : s ∈ ball (0 : ℝ) ε₀ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hBall₁ (s : ℝ) (hs : s ∈ Icc 1 c₁) : s ∈ ball (1 : ℝ) ε₁ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hC (s : ℝ) (hs : s ∈ Icc c₀ c₁) : (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s := by
    by_cases h₀ : s < 0
    · exact hNear₀ (hBall₀ s ⟨hs.1, h₀.le⟩)
    by_cases h₁ : 1 < s
    · exact hNear₁ (hBall₁ s ⟨h₁.le, hs.2⟩)
    exact hTC s ⟨le_of_not_gt h₀, le_of_not_gt h₁⟩
  let K₀ := Icc l (c₀ / 2)
  let K₁ := Icc ((1 + c₁) / 2) u
  have hK₀ : K₀ ⊆ Ico l 0 := fun _ hs => ⟨hs.1, hs.2.trans_lt (by linarith)⟩
  have hK₁ : K₁ ⊆ Ioc 1 u := fun _ hs => ⟨(by linarith : 1 < (1 + c₁) / 2).trans_le hs.1, hs.2⟩
  have hKG₀ : K₀ ⊆ G₀.source := hG₀Src.symm ▸ fun s hs => (hK₀ hs).2
  have hKG₁ : K₁ ⊆ G₁.source := hG₁Src.symm ▸ fun s hs => (hK₁ hs).1
  have hc₀K : c₀ ∈ interior K₀ := by
    rw [show K₀ = Icc l (c₀ / 2) from rfl, interior_Icc]
    exact ⟨hlc, by linarith⟩
  have hc₁K : c₁ ∈ interior K₁ := by
    rw [show K₁ = Icc ((1 + c₁) / 2) u from rfl, interior_Icc]
    exact ⟨by linarith, hcu⟩
  have hTNear₀ := (isOpen_ball.eventually_mem (hBall₀ c₀ ⟨le_rfl, hc₀.le⟩)).mono
    (fun s hs => hNear₀ hs)
  have hTNear₁ := (isOpen_ball.eventually_mem (hBall₁ c₁ ⟨hc₁.le, le_rfl⟩)).mono
    (fun s hs => hNear₁ hs)
  have hSlope₀ (s : ℝ) (hs : s ∈ K₀) : (0 : ℝ) < mfderiv (Model D) R f (Γ s) (W (Γ s)) := by
    have h := hK₀ hs
    exact hSlope s ⟨h.1, (h.2.trans (zero_lt_one.trans hu)).le⟩ h.2.ne (h.2.trans zero_lt_one).ne
  have hSlope₁ (s : ℝ) (hs : s ∈ K₁) : (0 : ℝ) < mfderiv (Model D) R f (Γ s) (W (Γ s)) := by
    have h := hK₁ hs
    exact hSlope s ⟨(hl.trans (zero_lt_one.trans h.1)).le, h.2⟩ (zero_lt_one.trans h.1).ne' h.1.ne'
  obtain ⟨S₀, hS₀, hSi₀, hHeight₀, hAxis₀, hGerm₀⟩ :=
    exists_separable_tube_along_transverse_orbit_branch f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      G₀ hG₀ hGi₀ Q hQ hQ₀ T hT hTi (fun z hz => by rw [hG₀Eq]; exact hHeightT z hz)
      isCompact_Icc hKG₀ hc₀K Γ y₀ (fun s hs => hL s (hK₀ hs)) (fun s hs => by
        rw [hG₀Eq]; exact hLevel s ⟨(hK₀ hs).1, ((hK₀ hs).2.trans (zero_lt_one.trans hu)).le⟩)
      hSlope₀ hTNear₀
  obtain ⟨S₁, hS₁, hSi₁, hHeight₁, hAxis₁, hGerm₁⟩ :=
    exists_separable_tube_along_transverse_orbit_branch f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      G₁ hG₁ hGi₁ Q hQ hQ₀ T hT hTi (fun z hz => by rw [hG₁Eq]; exact hHeightT z hz)
      isCompact_Icc hKG₁ hc₁K Γ y₁ (fun s hs => hR s (hK₁ hs)) (fun s hs => by
        rw [hG₁Eq]; exact hLevel s ⟨(hl.trans (zero_lt_one.trans (hK₁ hs).1)).le, (hK₁ hs).2⟩)
      hSlope₁ hTNear₁
  have hAxisL (s : ℝ) (hs : s ∈ Icc l c₀) : (s, (0 : Z)) ∈ S₀.source ∧ S₀ (s, 0) = Γ s :=
    hAxis₀ s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hAxisR (s : ℝ) (hs : s ∈ Icc c₁ u) : (s, (0 : Z)) ∈ S₁.source ∧ S₁ (s, 0) = Γ s :=
    hAxis₁ s ⟨(by linarith : (1 + c₁) / 2 ≤ c₁).trans hs.1, hs.2⟩
  have hc : c₀ < c₁ := hc₀.trans (zero_lt_one.trans hc₁)
  obtain ⟨rL, UL, L, hrL, _, hKUL, hLSrc, hLChart, hLInv, hLC, hLH, _, hLNear⟩ :=
    exists_glued_two_height_charts_along_compact_arc f H Q hlc.le hc.le Γ
      (hΓ.mono (Icc_subset_Icc le_rfl hcu.le)) S₀ T hS₀ hSi₀ hT hTi
      hAxisL hC hGerm₀ (fun z hz => by rw [← hG₀Eq]; exact hHeight₀ z hz) hHeightT
  have hL' (s : ℝ) (hs : s ∈ Icc l c₁) : (s, (0 : Z)) ∈ L.source ∧ L (s, 0) = Γ s :=
    ⟨hLSrc.symm ▸ ⟨hKUL hs, mem_ball_self hrL⟩, hLC s hs⟩
  obtain ⟨r, U, S, hr, hU, hKU, hSS, hS, hSi, hAxis, hHeight, hSNear, _⟩ :=
    exists_glued_two_height_charts_along_compact_arc f H Q (hlc.trans hc).le hcu.le Γ hΓ
      L S₁ hLChart hLInv hS₁ hSi₁ hL' hAxisR
      ((hLNear _ ⟨hc.le, le_rfl⟩).trans hGerm₁.symm) hLH
      (fun z hz => by rw [← hG₁Eq]; exact hHeight₁ z hz)
  have hOne : (1 : ℝ) ∈ Icc c₀ c₁ := ⟨(hc₀.trans zero_lt_one).le, hc₁.le⟩
  exact ⟨r, U, S, hr, hU, hKU, hSS, hS, hSi, hAxis, hHeight,
    (hSNear 1 ⟨((hlc.trans hc₀).trans zero_lt_one).le, hc₁.le⟩).trans (hLNear 1 hOne)⟩

end

end Uniruledness.AbelianCover
