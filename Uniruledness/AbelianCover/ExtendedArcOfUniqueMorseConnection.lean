import Uniruledness.AbelianCover.SmoothExtendedMorseConnectingArc

/-! Apply the extended arc construction to the actual
unique connecting trajectory of a Morse gradient flow. -/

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

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 1400 in
/-- When the connecting orbit is unique, the compact arc
extends smoothly and injectively along both opposite radial
branches, with its exterior endpoint heights strictly beyond
the two critical heights. -/
theorem exists_extended_arc_of_unique_morse_connection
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
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q))
    (hUnique : ∀ z, f z = f x → Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    (hFinite : {z | mfderiv (Model D) R f z = 0}.Finite)
    (hOnly : ∀ z, mfderiv (Model D) R f z = 0 → f z ∈ Icc (f p) (f q) → z = p ∨ z = q)
    (hWide : ∃ ε > 0, ∀ z, f z ∈ Icc (f p - ε) (f q + ε) →
      mfderiv (Model D) R f z ≠ 0 → (0 : ℝ) < mfderiv (Model D) R f z (W z))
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
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    ∃ (l u : ℝ) (Γ : ℝ → M) (y₀ y₁ : M) (v : V) (w : E'),
      l < 0 ∧ 1 < u ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      InjOn Γ (Icc l u) ∧ (∀ s ∈ Icc l u, ContMDiffAt R (Model D) ∞ Γ s) ∧
      Γ 0 = p ∧ Γ 1 = q ∧ (∀ s ∈ Icc l u, f (Γ s) = H s) ∧
      f q < H l ∧ H u < f p ∧ deriv H l < 0 ∧ deriv H u < 0 ∧
      (∀ s ∈ Icc l u, s ≠ 0 → s ≠ 1 → (0 : ℝ) < mfderiv (Model D) R f (Γ s) (W (Γ s))) ∧
      (∀ s ∈ Ico l 0, ∃ t, Γ s = Φ (y₀, t)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, Γ s = Φ (x, t)) ∧
      (∀ s ∈ Ioc 1 u, ∃ t, Γ s = Φ (y₁, t)) ∧
      (Γ =ᶠ[𝓝 0] fun s => c₀.symm (0, connectingOrbitInitialRadius (f p) (f q) s • v)) ∧
      (Γ =ᶠ[𝓝 1] fun s => c₁.symm (connectingOrbitTerminalRadius (f p) (f q) s • w, 0)) := by
  dsimp only
  have hpq := hx.1.trans hx.2
  obtain ⟨ε, hε, hReg⟩ := hWide
  obtain ⟨η, hη, hCrit⟩ := exists_wider_band_with_two_critical_points
    f hFinite hpq (fun z hz hfz => hOnly z hz hfz) hε
  have hSub : Icc (f p - η) (f q + η) ⊆ Icc (f p - ε) (f q + ε) :=
    Icc_subset_Icc (sub_le_sub_left hη.2 _) (by linarith [hη.2])
  have hPosBand (z : M) (hz : f z ∈ Icc (f p - η) (f q + η)) (hzp : z ≠ p) (hzq : z ≠ q) :
      (0 : ℝ) < mfderiv (Model D) R f z (W z) :=
    hReg z (hSub hz) (fun he => (hCrit z he hz).elim hzp hzq)
  have hIn (r : ℝ) (hr : r ∈ Icc (f p) (f q)) : r ∈ Icc (f p - η) (f q + η) :=
    ⟨(sub_le_self _ hη.1.le).trans hr.1, hr.2.trans (le_add_of_nonneg_right hη.1.le)⟩
  have hPos (z : M) (hz : f z ∈ Ioo (f p) (f q)) :
      (0 : ℝ) < mfderiv (Model D) R f z (W z) :=
    hPosBand z (hIn _ (Ioo_subset_Icc_self hz)) (fun he => hz.1.ne (congrArg f he).symm)
      (fun he => hz.2.ne (congrArg f he))
  have hUpper (z : M) (hz : f z ∈ Ioc (f p) (f q))
      (hd : mfderiv (Model D) R f z (W z) = 0) : z = q := by
    by_contra h
    exact (hPosBand z (hIn _ ⟨hz.1.le, hz.2⟩) (fun he => hz.1.ne (congrArg f he).symm) h).ne' hd
  have hLower (z : M) (hz : f z ∈ Ico (f p) (f q))
      (hd : mfderiv (Model D) R f z (W z) = 0) : z = p := by
    by_contra h
    exact (hPosBand z (hIn _ ⟨hz.1, hz.2.le⟩) h (fun he => hz.2.ne (congrArg f he))).ne' hd
  have hFixed (z : M) (hZ : W z = 0) (t : ℝ) : Φ (z, t) = z := by
    have he : (fun t => Φ (z, t)) = fun _ : ℝ => z :=
      isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hW.of_le (by simp))
        (hFlow z) (isMIntegralCurve_const hZ) (hZero z)
    exact congrFun he t
  have hFixedP := hFixed p ((hMatch₀ p hpU).trans (morseChartGradientField_eq_zero_at_center c₀ hp₀))
  have hFixedQ := hFixed q ((hMatch₁ q hqU).trans (morseChartGradientField_eq_zero_at_center c₁ hq₀))
  obtain ⟨y₀, y₁, _, _, r₀, r₁, v, w, hr₀, hr₁, hv, hw, _, _, _, _, hLim₀, hLim₁,
    hEsc₀, hEsc₁, hRad₀, hRad₁⟩ :=
    exists_escaping_opposite_radial_ends_of_unique_morse_connection f hf W hW Φ hΦ hZero
      hFlow hAdd hNonneg hCompact hx hPos hP hQ hUnique hUpper hLower c₀ c₁ hci₀ hci₁ hp₀ hq₀
      hHeight₀ hHeight₁ hU₀ hU₁ hpU hqU hSub₀ hSub₁ hMatch₀ hMatch₁
  have hEscL : ∃ t, f q < f (Φ (y₀, t)) := by obtain ⟨t, _, ht⟩ := hEsc₀; exact ⟨t, ht⟩
  have hEscR : ∃ t, f (Φ (y₁, t)) < f p := by obtain ⟨t, _, ht⟩ := hEsc₁; exact ⟨t, ht⟩
  obtain ⟨a, ha, b, hb, γL, γR, hLeft, hRight⟩ :=
    exists_height_coordinates_of_escaping_morse_branches f hf W Φ hΦ hZero hFlow hAdd hNonneg
      hpq hFixedP hFixedQ hη.1 hPosBand hLim₀ hLim₁ hEscL hEscR
  obtain ⟨τ, γ, _, hγ, hInjγ, hγHeight, hγInv⟩ :=
    exists_smooth_connecting_orbit_height_parametrization f hf W Φ hΦ x p q hFlow hNonneg hPos hP hQ
  have hCoord : IsOrbitHeightCoordinateOn (D := D) f Φ x (Ioo (f p) (f q)) γ :=
    ⟨hγ, hInjγ, fun r hr => ⟨⟨τ r, (hγHeight r hr).1⟩, (hγHeight r hr).2⟩, fun t ht => (hγInv t ht).2⟩
  have hMatchHeight {o : M} {A : Set ℝ} {g : ℝ → M}
      (hG : IsOrbitHeightCoordinateOn (D := D) f Φ o A g) {r t : ℝ} {z : M}
      (hr : r ∈ A) (hz : f z = r) (he : Φ (o, t) = z) : g r = z := by
    have hF : f (Φ (o, t)) = r := (congrArg f he).trans hz
    exact (congrArg g hF).symm.trans ((hG.2.2.2 t (hF.symm ▸ hr)).trans he)
  have hVal₀ {d : ℝ} (e : ℝ) (he : |e| = d)
      (hTarget : ((0 : E), e • v) ∈ c₀.target) : f (c₀.symm (0, e • v)) = f p + d ^ 2 := by
    rw [hHeight₀ _ (c₀.map_target hTarget), c₀.right_inv hTarget]
    simp [quadraticMorseFunction, norm_smul, hv, Real.norm_eq_abs, he]
  have hVal₁ {d : ℝ} (e : ℝ) (he : |e| = d)
      (hTarget : (e • w, (0 : V')) ∈ c₁.target) : f (c₁.symm (e • w, 0)) = f q - d ^ 2 := by
    rw [hHeight₁ _ (c₁.map_target hTarget), c₁.right_inv hTarget]
    simp [quadraticMorseFunction, norm_smul, hw, Real.norm_eq_abs, he, sub_eq_add_neg]
  have hAxis₀ (d : ℝ) (hd : d ∈ Ioo 0 r₀) (hfD : f p + d ^ 2 ∈ Ioo (f p) (f q)) :
      γ (f p + d ^ 2) = c₀.symm (0, d • v) := by
    obtain ⟨ht, _, ⟨s, hs⟩, _⟩ := hRad₀ d hd
    exact hMatchHeight hCoord hfD (hVal₀ d (abs_of_pos hd.1) ht) hs
  have hAxis₁ (d : ℝ) (hd : d ∈ Ioo 0 r₁) (hfD : f q - d ^ 2 ∈ Ioo (f p) (f q)) :
      γ (f q - d ^ 2) = c₁.symm (d • w, 0) := by
    obtain ⟨ht, _, ⟨s, hs⟩, _⟩ := hRad₁ d hd
    exact hMatchHeight hCoord hfD (hVal₁ d (abs_of_pos hd.1) ht) hs
  obtain ⟨Γ₀, hΓInj, hΓSm, hΓp, hΓq, hΓH, hΓC, hGerm₀, hGerm₁⟩ :=
    exists_smooth_compact_morse_connecting_orbit f hpq c₀ c₁ hci₀ hci₁ (hSub₀ hpU) (hSub₁ hqU) hp₀ hq₀
      v w hr₀ hr₁ γ hγ (fun r hr => (hγHeight r hr).2) hAxis₀ hAxis₁
  let H₀ := connectingOrbitCompactHeight (f p) (f q)
  let ρ₀ := connectingOrbitInitialRadius (f p) (f q)
  let ρ₁ := connectingOrbitTerminalRadius (f p) (f q)
  have hGermL : (fun s => γL (H₀ s)) =ᶠ[𝓝[<] (0 : ℝ)] Γ₀ := by
    have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), -ρ₀ s < r₀ ∧ H₀ s < b := by
      have hA := (contDiff_connectingOrbitInitialRadius (f p) (f q)).neg.continuous
      have hB := (contDiff_connectingOrbitCompactHeight hpq.le).continuous
      exact ((isOpen_lt hA continuous_const).eventually_mem
        (show -ρ₀ 0 < r₀ by simpa [ρ₀, connectingOrbitInitialRadius_zero] using hr₀)).and
        ((isOpen_lt hB continuous_const).eventually_mem
          (show H₀ 0 < b by simpa [H₀, connectingOrbitCompactHeight_zero] using hpq.trans hb.1))
    filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds,
      hGerm₀.filter_mono nhdsWithin_le_nhds] with s hs hNearS hG
    have hNeg : ρ₀ s < 0 := connectingOrbitInitialRadius_neg hpq hs
    have hHeight : H₀ s = f p + ρ₀ s ^ 2 := connectingOrbitCompactHeight_initial hpq.le s
    have hInL : H₀ s ∈ Ioo (f p) b :=
      ⟨hHeight ▸ lt_add_of_pos_right _ (sq_pos_of_ne_zero hNeg.ne), hNearS.2⟩
    obtain ⟨_, ht, _, ⟨t, hp⟩⟩ := hRad₀ (-ρ₀ s) ⟨neg_pos.mpr hNeg, hNearS.1⟩
    rw [neg_smul, neg_neg] at ht hp
    have he : |ρ₀ s| = -ρ₀ s := abs_of_neg hNeg
    have hvH : f (c₀.symm (0, ρ₀ s • v)) = H₀ s := by
      rw [hVal₀ (ρ₀ s) he ht, hHeight]
      ring
    exact (hMatchHeight hLeft hInL hvH hp).trans hG.symm
  have hGermR : (fun s => γR (H₀ s)) =ᶠ[𝓝[>] (1 : ℝ)] Γ₀ := by
    have hNear : ∀ᶠ s in 𝓝 (1 : ℝ), -ρ₁ s < r₁ ∧ a < H₀ s := by
      have hA := (contDiff_connectingOrbitTerminalRadius (f p) (f q)).neg.continuous
      have hB := (contDiff_connectingOrbitCompactHeight hpq.le).continuous
      exact ((isOpen_lt hA continuous_const).eventually_mem
        (show -ρ₁ 1 < r₁ by simpa [ρ₁, connectingOrbitTerminalRadius_one] using hr₁)).and
        ((isOpen_lt continuous_const hB).eventually_mem
          (show a < H₀ 1 by simpa [H₀, connectingOrbitCompactHeight_one] using ha.2.trans hpq))
    filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds,
      hGerm₁.filter_mono nhdsWithin_le_nhds] with s hs hNearS hG
    have hNeg : ρ₁ s < 0 := connectingOrbitTerminalRadius_neg hpq hs
    have hHeight : H₀ s = f q - ρ₁ s ^ 2 := connectingOrbitCompactHeight_terminal hpq.le s
    have hInR : H₀ s ∈ Ioo a (f q) :=
      ⟨hNearS.2, hHeight ▸ sub_lt_self _ (sq_pos_of_ne_zero hNeg.ne)⟩
    obtain ⟨_, ht, _, ⟨t, hp⟩⟩ := hRad₁ (-ρ₁ s) ⟨neg_pos.mpr hNeg, hNearS.1⟩
    rw [neg_smul, neg_neg] at ht hp
    have he : |ρ₁ s| = -ρ₁ s := abs_of_neg hNeg
    have hvH : f (c₁.symm (ρ₁ s • w, 0)) = H₀ s := by
      rw [hVal₁ (ρ₁ s) he ht, hHeight]
      ring
    exact (hMatchHeight hRight hInR hvH hp).trans hG.symm
  let O (y : M) := range (fun t => Φ (y, t))
  have hMono (z : M) : Monotone (fun t => f (Φ (z, t))) :=
    monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg z
  obtain ⟨hLC, hLR, hCR⟩ :=
    disjoint_escaping_and_connecting_morse_orbits f hf.continuous Φ hAdd hMono hP hQ hLim₁ hEscL hEscR
  have hAvoidL {z : M} (hz : f z ≤ f q) (hF : ∀ t, Φ (z, t) = z) : z ∉ O y₀ := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := hEscL
    have hEq := orbit_range_eq_of_common_point Φ hAdd (ht.trans (hZero z).symm)
    obtain ⟨u, hu⟩ := hEq ▸ mem_range_self s
    change Φ (z, u) = _ at hu
    rw [hF] at hu
    exact hs.not_ge (hu ▸ hz)
  have hAvoidR {z : M} (hz : f p ≤ f z) (hF : ∀ t, Φ (z, t) = z) : z ∉ O y₁ := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := hEscR
    have hEq := orbit_range_eq_of_common_point Φ hAdd (ht.trans (hZero z).symm)
    obtain ⟨u, hu⟩ := hEq ▸ mem_range_self s
    change Φ (z, u) = _ at hu
    rw [hF] at hu
    exact hs.not_ge (hu ▸ hz)
  have hImgC : Γ₀ '' Icc (0 : ℝ) 1 ⊆ insert p (insert q (O x)) := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with h₀ | h₀
    · exact mem_insert_iff.mpr (Or.inl (h₀.symm ▸ hΓp))
    rcases hs.2.eq_or_lt with h₁ | h₁
    · exact mem_insert_of_mem _ (mem_insert_iff.mpr (Or.inl (h₁ ▸ hΓq)))
    exact mem_insert_of_mem _ (mem_insert_of_mem _ (by
      rw [hΓC s ⟨h₀, h₁⟩]
      have he := (hγHeight _ (connectingOrbitCompactHeight_between hpq ⟨h₀, h₁⟩)).1
      exact ⟨τ _, he.symm⟩))
  have hImgL : γL '' Ioo (f p) b ⊆ O y₀ := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht⟩ := (hLeft.2.2.1 r hr).1
    exact ⟨t, ht.symm⟩
  have hImgR : γR '' Ioo a (f q) ⊆ O y₁ := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht⟩ := (hRight.2.2.1 r hr).1
    exact ⟨t, ht.symm⟩
  have hDisLC : Disjoint (γL '' Ioo (f p) b) (Γ₀ '' Icc 0 1) := by
    apply Set.disjoint_left.mpr
    intro z hzL hzC
    rcases mem_insert_iff.mp (hImgC hzC) with rfl | hzC
    · exact hAvoidL hpq.le hFixedP (hImgL hzL)
    rcases mem_insert_iff.mp hzC with rfl | hzC
    · exact hAvoidL le_rfl hFixedQ (hImgL hzL)
    exact Set.disjoint_left.mp hLC (hImgL hzL) hzC
  have hDisCR : Disjoint (Γ₀ '' Icc 0 1) (γR '' Ioo a (f q)) := by
    apply Set.disjoint_left.mpr
    intro z hzC hzR
    rcases mem_insert_iff.mp (hImgC hzC) with rfl | hzC
    · exact hAvoidR le_rfl hFixedP (hImgR hzR)
    rcases mem_insert_iff.mp hzC with rfl | hzC
    · exact hAvoidR hpq.le hFixedQ (hImgR hzR)
    exact Set.disjoint_left.mp hCR hzC (hImgR hzR)
  obtain ⟨l, hl, u, hu, Γ, hInj, hSm, hC, he₀, he₁, hEL, hER, hML, hMR, hTop, hHigh, hLow,
    hDerL, hDerR⟩ := exists_smooth_extended_morse_connecting_arc f hpq Γ₀ hΓSm hΓInj hΓH
      ha.2 hb.1 zero_lt_one γL γR hLeft.1 hRight.1 (fun r hr => (hLeft.2.2.1 r hr).2)
      (fun r hr => (hRight.2.2.1 r hr).2) hGermL hGermR hDisLC
      (hLR.mono hImgL hImgR) hDisCR
  refine ⟨l, u, Γ, y₀, y₁, v, w, hl, hu, hv, hw, hInj, hSm,
    (hC ⟨le_rfl, zero_le_one⟩).trans hΓp, (hC ⟨zero_le_one, le_rfl⟩).trans hΓq,
    hTop, hHigh, hLow, hDerL, hDerR, ?_, ?_, ?_, ?_, he₀.trans hGerm₀, he₁.trans hGerm₁⟩
  · intro s hs hs₀ hs₁
    by_cases h₀ : s < 0
    · have hR := hML ⟨hs.1, h₀⟩
      have hMem : Γ s ∈ O y₀ := by
        rw [hEL h₀]
        exact hImgL ⟨_, hR, rfl⟩
      apply hPosBand
      · rw [hTop s hs]
        exact ⟨(sub_le_self _ hη.1.le).trans hR.1.le, hR.2.le.trans hb.2.le⟩
      · exact fun he => hAvoidL hpq.le hFixedP (he ▸ hMem)
      · exact fun he => hAvoidL le_rfl hFixedQ (he ▸ hMem)
    by_cases h₁ : 1 < s
    · have hR := hMR ⟨h₁, hs.2⟩
      have hMem : Γ s ∈ O y₁ := by
        rw [hER h₁]
        exact hImgR ⟨_, hR, rfl⟩
      apply hPosBand
      · rw [hTop s hs]
        exact ⟨ha.1.le.trans hR.1.le, hR.2.le.trans (le_add_of_nonneg_right hη.1.le)⟩
      · exact fun he => hAvoidR le_rfl hFixedP (he ▸ hMem)
      · exact fun he => hAvoidR hpq.le hFixedQ (he ▸ hMem)
    have hsI : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (le_of_not_gt h₀) hs₀.symm, lt_of_le_of_ne (le_of_not_gt h₁) hs₁⟩
    apply hPos
    rw [hC (Ioo_subset_Icc_self hsI), hΓH _ (Ioo_subset_Icc_self hsI)]
    exact connectingOrbitCompactHeight_between hpq hsI
  · intro s hs
    obtain ⟨t, ht⟩ := (hLeft.2.2.1 _ (hML hs)).1
    exact ⟨t, (hEL hs.2).trans ht⟩
  · intro s hs
    obtain ⟨t, ht⟩ := (hCoord.2.2.1 _ (connectingOrbitCompactHeight_between hpq hs)).1
    exact ⟨t, (hC (Ioo_subset_Icc_self hs)).trans ((hΓC s hs).trans ht)⟩
  · intro s hs
    obtain ⟨t, ht⟩ := (hRight.2.2.1 _ (hMR hs)).1
    exact ⟨t, (hER hs.1).trans ht⟩

end

end Uniruledness.AbelianCover
