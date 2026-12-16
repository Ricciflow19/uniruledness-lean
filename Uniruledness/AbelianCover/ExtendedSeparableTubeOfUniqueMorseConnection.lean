import Uniruledness.AbelianCover.SeparableTubeOfConnectingGradientOrbit
import Uniruledness.AbelianCover.ExtendedArcOfUniqueMorseConnection
import Uniruledness.AbelianCover.SeparableTubeAlongExtendedMorseArc
import Uniruledness.AbelianCover.ConnectingMorseTubeCriticalPoints

/-! One separable chart along the unique Morse connection
and its opposite branches past both critical heights. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M E V E' V' : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 10500000 in
set_option maxRecDepth 1600 in
/-- A unique adjacent-index connecting orbit and both of
its escaping radial branches have one separable chart.
Its critical points are precisely the two Morse endpoints. -/
theorem exists_extended_separable_tube_of_unique_morse_connection
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model (I → ℝ)) y)
    (hW : ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
      (fun y => TotalSpace.mk' (I → ℝ) y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model (I → ℝ)) R f y (W y))
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {m : ℝ} (hpm : f p < m) (hmq : m < f q)
    (x : {y : M // f y = m})
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f y (W y))
    (hP : Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q))
    (hUnique : ∀ z, f z = m → Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x.val)
    (hFinite : {z | mfderiv (Model (I → ℝ)) R f z = 0}.Finite)
    (hOnly : ∀ z, mfderiv (Model (I → ℝ)) R f z = 0 → f z ∈ Icc (f p) (f q) → z = p ∨ z = q)
    (hWide : ∃ ε > 0, ∀ z, f z ∈ Icc (f p - ε) (f q + ε) →
      mfderiv (Model (I → ℝ)) R f z ≠ 0 → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f z (W z))
    {d : ℕ} (B : RegularLevelAtlas (I := I) f m d) (hd : 1 < d)
    (hDim : finrank ℝ E + finrank ℝ V = d + 1)
    (hIndex : finrank ℝ E' = finrank ℝ E + 1) (hCoindex : finrank ℝ V = finrank ℝ V' + 1)
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hc₀ : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ c₀ c₀.source)
    (hci₀ : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ c₀.symm c₀.target)
    (hc₁ : ContMDiffOn (Model (I → ℝ)) (Model (E' × V')) ∞ c₁ c₁.source)
    (hci₁ : ContMDiffOn (Model (E' × V')) (Model (I → ℝ)) ∞ c₁.symm c₁.target)
    (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (hHeight₀ : ∀ y ∈ c₀.source, f y = f p + quadraticMorseFunction (c₀ y))
    (hHeight₁ : ∀ y ∈ c₁.source, f y = f q + quadraticMorseFunction (c₁ y))
    {U₀ U₁ : Set M} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hpU : p ∈ U₀) (hqU : q ∈ U₁)
    (hSub₀ : U₀ ⊆ c₀.source) (hSub₁ : U₁ ⊆ c₁.source)
    (hMatch₀ : ∀ y ∈ U₀, W y = morseChartGradientField c₀ y)
    (hMatch₁ : ∀ y ∈ U₁, W y = morseChartGradientField c₁ y) :
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    ∃ (v : V) (_ : ‖v‖ = 1) (l u r : ℝ) (U : Set ℝ) (Γ : ℝ → M)
      (T : OpenPartialHomeomorph (ℝ × (E × OrthogonalTo v)) M),
      l < 0 ∧ 1 < u ∧ 0 < r ∧ IsOpen U ∧ Icc l u ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Model (ℝ × (E × OrthogonalTo v))) (Model (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (Model (I → ℝ)) (Model (ℝ × (E × OrthogonalTo v))) ∞ T.symm T.target ∧
      T (0, 0) = p ∧ T (1, 0) = q ∧
      (∀ s ∈ Icc l u, T (s, 0) = Γ s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, T (s, 0) = Φ (x.val, t)) ∧
      (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) ∧
      f q < H l ∧ H u < f p ∧ deriv H l < 0 ∧ deriv H u < 0 ∧
      {y ∈ T.target | mfderiv (Model (I → ℝ)) R f y = 0} = {p, q} := by
  dsimp only
  have hpq := hpm.trans hmq
  have hx : f x.val ∈ Ioo (f p) (f q) := x.property.symm ▸ ⟨hpm, hmq⟩
  obtain ⟨l, u, Γ, y₀, y₁, v, w, hl, hu, hv, hw, hΓInj, _, hΓp, hΓq, hΓH, hOutL, hOutR, hDL, hDR,
    hSlope, hLeft, hCore, hRight, hGerm₀, hGerm₁⟩ :=
    exists_extended_arc_of_unique_morse_connection f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hCompact
      hx hP hQ (fun y hy => hUnique y (hy.trans x.property)) hFinite hOnly hWide c₀ c₁ hci₀ hci₁
      hp₀ hq₀ hHeight₀ hHeight₁ hU₀ hU₁ hpU hqU hSub₀ hSub₁ hMatch₀ hMatch₁
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  let Z := E × OrthogonalTo v
  have hSub : Icc (0 : ℝ) 1 ⊆ Icc l u := Icc_subset_Icc hl.le hu.le
  have hCompat (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 2) :
      H s = connectingOrbitCompactHeight (f p) (f q) s :=
    extendedConnectingOrbitHeight_eq_compact
      (show s ∈ Icc (-(1 : ℝ)) (1 + 1) by simpa only [one_add_one_eq_two] using Ioo_subset_Icc_self hs)
  have hCenterHeight (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      f (Γ s) = connectingOrbitCompactHeight (f p) (f q) s :=
    (hΓH s (hSub hs)).trans (hCompat s ⟨(by norm_num : (-1 : ℝ) < 0).trans_le hs.1,
      hs.2.trans_lt (by norm_num : (1 : ℝ) < 2)⟩)
  obtain ⟨r₀, U₀', T₀, hr₀, _, hKU₀, hT₀Src, hT₀, hTi₀, hCenter₀, hProfile₀, hNear₀, hNear₁⟩ :=
    exists_separable_tube_of_connecting_gradient_arc f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hCompact
      hpm hmq x hPos hP hQ B hd hDim hIndex hCoindex c₀ c₁ hc₀ hci₀ hc₁ hci₁ hp₀ hq₀
      hHeight₀ hHeight₁ (hSub₀ hpU) (hSub₁ hqU) v hv w hw Γ
      (hΓInj.mono hSub) hCenterHeight hCore hGerm₀ hGerm₁
  let A := Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Z)
  let T := T₀.restrOpen A (isOpen_Ioo.prod isOpen_univ)
  have hProfile (z : ℝ × Z) (hz : z ∈ T.source) : f (T z) = H z.1 + quadraticMorseFunction z.2 := by
    change f (T₀ z) = _
    rw [hProfile₀ z hz.1, hCompat z.1 hz.2.1]
  have hCenter (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s := by
    refine ⟨⟨hT₀Src.symm ▸ ⟨hKU₀ hs, mem_ball_self hr₀⟩, ⟨?_, mem_univ _⟩⟩, hCenter₀ s hs⟩
    exact ⟨(by norm_num : (-1 : ℝ) < 0).trans_le hs.1, hs.2.trans_lt (by norm_num : (1 : ℝ) < 2)⟩
  let ι (s : ℝ) : ℝ × Z := (s, 0)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hNearT₀ : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s :=
    ((hι.continuousAt.eventually (T.open_source.eventually_mem (hCenter 0 ⟨le_rfl, zero_le_one⟩).1)).and hNear₀)
  have hNearT₁ : ∀ᶠ s in 𝓝 (1 : ℝ), (s, (0 : Z)) ∈ T.source ∧ T (s, 0) = Γ s :=
    ((hι.continuousAt.eventually (T.open_source.eventually_mem (hCenter 1 ⟨zero_le_one, le_rfl⟩).1)).and hNear₁)
  have hQZ : ContDiff ℝ ∞ (quadraticMorseFunction (E := E) (V := OrthogonalTo v)) :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  obtain ⟨r, U, S, hr, hU, hKU, hSrc, hS, hSi, hAxis, hSProfile⟩ :=
    exists_separable_tube_along_extended_morse_arc f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hpq 1 hl hu Γ hΓInj
      y₀ y₁ hLeft hRight hSlope hΓH quadraticMorseFunction hQZ (by simp [quadraticMorseFunction])
      T (hT₀.mono inter_subset_left) (hTi₀.mono inter_subset_left) hProfile hCenter hNearT₀ hNearT₁
  have hs₀ : (0 : ℝ) ∈ Icc l u := hSub ⟨le_rfl, zero_le_one⟩
  have hs₁ : (1 : ℝ) ∈ Icc l u := hSub ⟨zero_le_one, le_rfl⟩
  have hAt₀ : ((0 : ℝ), (0 : Z)) ∈ S.source := hSrc.symm ▸ ⟨hKU hs₀, mem_ball_self hr⟩
  have hAt₁ : ((1 : ℝ), (0 : Z)) ∈ S.source := hSrc.symm ▸ ⟨hKU hs₁, mem_ball_self hr⟩
  have hpS := (hAxis 0 hs₀).trans hΓp
  have hqS := (hAxis 1 hs₁).trans hΓq
  have hScrit := critical_set_in_separable_two_critical_point_tube hf H
    ((contDiff_extendedConnectingOrbitHeight hpq.le 1).differentiable (by simp))
    (deriv_extendedConnectingOrbitHeight_eq_zero_iff hpq zero_lt_one) S hS hSi hAt₀ hAt₁ hpS hqS hSProfile
  refine ⟨v, hv, l, u, r, U, Γ, S, hl, hu, hr, hU, hKU, hSrc, hS, hSi, hpS, hqS,
    hAxis, ?_, hSProfile, hOutL, hOutR, hDL, hDR, hScrit⟩
  intro s hs
  obtain ⟨t, ht⟩ := hCore s hs
  exact ⟨t, (hAxis s (hSub (Ioo_subset_Icc_self hs))).trans ht⟩

end

end Uniruledness.AbelianCover
