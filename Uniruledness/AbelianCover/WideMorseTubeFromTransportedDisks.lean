import Uniruledness.AbelianCover.CubicMorseConnectingProfile
import Uniruledness.AbelianCover.MorseEndpointChartBridge
import Uniruledness.AbelianCover.MorseWidthChartFromAlignedWings
import Uniruledness.AbelianCover.TransportedMorseDisksOfUniqueConnection
import Uniruledness.AbelianCover.QuadraticMorseAxisSplitting

/-! The full transported disks supply the two wide radial cores.
Their common regular tube preserves the actual limiting slices. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {E V E' V' D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [Nontrivial V']
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M] [IsManifold (J D) ∞ M]

set_option maxHeartbeats 26000000 in
set_option synthInstance.maxHeartbeats 1200000 in
/-- A transverse unique connection between adjacent Morse indices has a
separable chart with enough transverse width to reach the common regular
height at every axial coordinate. -/
theorem exists_wide_morse_tube_of_transported_disks
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (W : ∀ y : M, TangentSpace (J D) y)
    (Φ : M × ℝ → M) (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := J D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (J D) R f y (W y))
    {x p q : M} (hx : f x ∈ Ioo (f p) (f q))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (J D) R f y (W y))
    (hUnique : ∀ y, Tendsto (fun t => Φ (y, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) → ∃ s, Φ (y, s) = x)
    {a b : ℝ} (ha : f p < a) (ham : a < f x) (hmb : f x < b) (hb : b < f q)
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hDisks : HasTransportedMorseDisksOfUniqueConnection (D := D) f Φ x p q a b c₀ c₁)
    (hIndex : finrank ℝ E' = finrank ℝ E + 1) (hCoindex : finrank ℝ V = finrank ℝ V' + 1)
    (C : OpenPartialHomeomorph (ℝ × (E × V')) M)
    (hC : ContMDiffOn (J (ℝ × (E × V'))) (J D) ∞ C C.source)
    (hCi : ContMDiffOn (J D) (J (ℝ × (E × V'))) ∞ C.symm C.target)
    (hCS : (f x, (0 : E × V')) ∈ C.source) (hCx : C (f x, 0) = x)
    (hCH : ∀ z ∈ C.source, f (C z) = z.1)
    (hCB : ∀ z ∈ C.source, Tendsto (fun t => Φ (C z, t)) atBot (𝓝 p) ↔ z.2.1 = 0)
    (hCF : ∀ z ∈ C.source, Tendsto (fun t => Φ (C z, t)) atTop (𝓝 q) ↔ z.2.2 = 0)
    (hpOut : p ∉ C.target) (hqOut : q ∉ C.target) :
    let H := cubicMorseConnectingProfile (f p) (f q)
    ∃ l ∈ Ioo (-(1 / 2 : ℝ)) 0, ∃ u ∈ Ioo (1 : ℝ) (3 / 2),
      H l = f x ∧ H u = f x ∧
      ∃ S : OpenPartialHomeomorph (ℝ × (E × V')) M,
        ContMDiffOn (J (ℝ × (E × V'))) (J D) ∞ S S.source ∧
        ContMDiffOn (J D) (J (ℝ × (E × V'))) ∞ S.symm S.target ∧
        (∀ z ∈ S.source, f (S z) = H z.1 + quadraticMorseFunction z.2) ∧
        S (0, 0) = p ∧ S (1, 0) = q ∧
        ∃ ε > 0, ∃ δ > 0, morseHeightWidthRegion H (f x) ε (l - δ) (u + δ) ⊆ S.source := by
  dsimp only
  let m := f x
  let H := cubicMorseConnectingProfile (f p) (f q)
  let Z := E × V'
  let Qf := quadraticMorseFunction (E := E) (V := V')
  have hpq := hx.1.trans hx.2
  have hH : ContDiff ℝ ∞ H := contDiff_cubicMorseConnectingProfile _ _
  have hQf : ContDiff ℝ ∞ Qf := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  obtain ⟨l, hl, mid, hmid, u, hu, hlH, hmH, huH, hLow, hHigh⟩ :=
    exists_cubic_morse_crossover_parameters hx
  change H mid = m at hmH
  obtain ⟨r₀, r₁, P₀, P₁, hr₀, hr₁, hP₀S, hP₁S, hP₀, hP₀i, hP₁, hP₁i,
    hp₀, hq₁, hP₀H, hP₁H, _, _, hBack, hForward, _, ⟨v, w, hv, hw, hRay₀, hRay₁⟩⟩ := hDisks
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
  have hw₀ : w ≠ 0 := fun h => by simp [h] at hw
  let : Fact (finrank ℝ E' = finrank ℝ E + 1) := ⟨hIndex⟩
  let : Fact (finrank ℝ V = finrank ℝ V' + 1) := ⟨hCoindex⟩
  let A : E ≃ₗᵢ[ℝ] OrthogonalTo w :=
    (stdOrthonormalBasis ℝ E).equiv (OrthonormalBasis.fromOrthogonalSpanSingleton (finrank ℝ E) hw₀) (Equiv.refl _)
  let B : V' ≃ₗᵢ[ℝ] OrthogonalTo v :=
    (stdOrthonormalBasis ℝ V').equiv (OrthonormalBasis.fromOrthogonalSpanSingleton (finrank ℝ V') hv₀) (Equiv.refl _)
  let L₀ := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr B.toContinuousLinearEquiv)).trans (positiveMorseAxisLinearEquiv v hv)
  let L₁ := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (A.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ V'))).trans (negativeMorseAxisLinearEquiv w hw)
  have hL₀first (t : ℝ) (z : Z) : (L₀ (t, z)).1 = z.1 := rfl
  have hL₁second (t : ℝ) (z : Z) : (L₁ (t, z)).2 = z.2 := rfl
  have hL₀norm (t : ℝ) (z : Z) : ‖(L₀ (t, z)).2‖ ^ 2 = t ^ 2 + ‖z.2‖ ^ 2 := by
    change ‖unitAxisLinearEquiv v hv (t, B z.2)‖ ^ 2 = _
    rw [unitAxisLinearEquiv_norm_sq, B.norm_map]
  have hL₁norm (t : ℝ) (z : Z) : ‖(L₁ (t, z)).1‖ ^ 2 = t ^ 2 + ‖z.1‖ ^ 2 := by
    change ‖unitAxisLinearEquiv w hw (t, A z.1)‖ ^ 2 = _
    rw [unitAxisLinearEquiv_norm_sq, A.norm_map]
  have hL₀axis (t : ℝ) : L₀ (t, (0 : Z)) = (0, t • v) := by
    change ((0 : E), unitAxisLinearEquiv v hv (t, B 0)) = _
    rw [B.map_zero]; simp [unitAxisLinearEquiv_apply]
  have hL₁axis (t : ℝ) : L₁ (t, (0 : Z)) = (t • w, 0) := by
    change (unitAxisLinearEquiv w hw (t, A 0), (0 : V')) = _
    rw [A.map_zero]; simp [unitAxisLinearEquiv_apply]
  have hL₀H (z : ℝ × Z) (hz : L₀ z ∈ P₀.source) :
      f (P₀ (L₀ z)) = f p + (1 : ℝ) * z.1 ^ 2 + Qf z.2 := by
    rw [hP₀H _ hz, quadraticMorseHeight, quadraticMorseFunction]
    change f p + (‖(L₀ z).2‖^2 - ‖(L₀ z).1‖^2) =
      f p + 1 * z.1^2 + (‖z.2.2‖^2 - ‖z.2.1‖^2)
    have he : z = (z.1,z.2) := Prod.eta _
    nth_rw 1 [he]
    rw [hL₀norm, hL₀first]
    ring
  have hL₁H (z : ℝ × Z) (hz : L₁ z ∈ P₁.source) :
      f (P₁ (L₁ z)) = f q + (-1 : ℝ) * z.1 ^ 2 + Qf z.2 := by
    rw [hP₁H _ hz, quadraticMorseHeight, quadraticMorseFunction]
    change f q + (‖(L₁ z).2‖^2 - ‖(L₁ z).1‖^2) =
      f q + (-1) * z.1^2 + (‖z.2.2‖^2 - ‖z.2.1‖^2)
    have he : z = (z.1,z.2) := Prod.eta _
    nth_rw 1 [he]
    rw [hL₁norm, hL₁second]
    ring
  obtain ⟨s₀, s₁, hs₀, hs₁, hs₀s, hs₀i, hs₁s, hs₁i, hs₀z, hs₁z, hHs₀, hHs₁, hSPos⟩ :=
    exists_cubic_morse_radial_parameter_charts hpq
  obtain ⟨P, B₀, hPS, hP, hPi, hB₀, hB₀i, hPEq, hPH, hB₀H, hBridge₀, hB₀Inv⟩ :=
    exists_morse_endpoint_parameter_and_regular_charts f P₀.symm hP₀i hP₀ L₀ s₀ hs₀s hs₀i Qf hQf H
      (f p) 1 one_ne_zero (fun t ht => by simpa using hHs₀ t ht) hL₀H
  obtain ⟨Q, B₁, hQS, hQ, hQi, hB₁, hB₁i, hQEq, hQH, hB₁H, hBridge₁, hB₁Inv⟩ :=
    exists_morse_endpoint_parameter_and_regular_charts f P₁.symm hP₁i hP₁ L₁ s₁ hs₁s hs₁i Qf hQf H
      (f q) (-1) (by norm_num) (fun t ht => by simpa [sub_eq_add_neg] using hHs₁ t ht) hL₁H
  have hCore₀ (z : ℝ × Z) (hz : z ∈ morseHeightWidthRegion H m 0 l mid) :
      z ∈ P.source ∧ z.2.1 = 0 := by
    have hHmem := hLow z.1 hz.1
    have hNeg := mem_closedBall_zero_iff.mp hz.2.1
    have hPos := mem_closedBall_zero_iff.mp hz.2.2
    change ‖z.2.1‖ ≤ Real.sqrt (max (H z.1 - m) 0 + 0) at hNeg
    change ‖z.2.2‖ ≤ Real.sqrt (max (m - H z.1) 0 + 0) at hPos
    rw [max_eq_right (sub_nonpos.mpr hHmem.2), add_zero, Real.sqrt_zero] at hNeg
    rw [max_eq_left (sub_nonneg.mpr hHmem.2), add_zero] at hPos
    have hZero : z.2.1 = 0 := norm_eq_zero.mp (le_antisymm hNeg (norm_nonneg _))
    have hT : z.1 ∈ s₀.source := hs₀.symm ▸ mem_Iio.mpr (hz.1.2.trans_lt hmid.2)
    have hSquare := (Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr hHmem.2)).mp hPos
    refine ⟨?_, hZero⟩
    rw [hPS]
    refine ⟨hT, hP₀S ⟨?_, ?_⟩⟩
    · rw [hL₀first, hZero]
      exact mem_closedBall_self hr₀.le
    · apply mem_closedBall_zero_iff.mpr
      apply (Real.le_sqrt (norm_nonneg _) (by linarith [hx.1, hmb])).mpr
      rw [hL₀norm]
      linarith [hHs₀ z.1 hT]
  have hCore₁ (z : ℝ × Z) (hz : z ∈ morseHeightWidthRegion H m 0 mid u) :
      z ∈ Q.source ∧ z.2.2 = 0 := by
    have hHmem := hHigh z.1 hz.1
    have hNeg := mem_closedBall_zero_iff.mp hz.2.1
    have hPos := mem_closedBall_zero_iff.mp hz.2.2
    change ‖z.2.1‖ ≤ Real.sqrt (max (H z.1 - m) 0 + 0) at hNeg
    change ‖z.2.2‖ ≤ Real.sqrt (max (m - H z.1) 0 + 0) at hPos
    rw [max_eq_left (sub_nonneg.mpr hHmem.1), add_zero] at hNeg
    rw [max_eq_right (sub_nonpos.mpr hHmem.1), add_zero, Real.sqrt_zero] at hPos
    have hZero : z.2.2 = 0 := norm_eq_zero.mp (le_antisymm hPos (norm_nonneg _))
    have hT : z.1 ∈ s₁.source := hs₁.symm ▸ mem_Ioi.mpr (hmid.1.trans_le hz.1.1)
    have hSquare := (Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr hHmem.1)).mp hNeg
    refine ⟨?_, hZero⟩
    rw [hQS]
    refine ⟨hT, hP₁S ⟨?_, ?_⟩⟩
    · apply mem_closedBall_zero_iff.mpr
      apply (Real.le_sqrt (norm_nonneg _) (by linarith [hx.2, ham])).mpr
      rw [hL₁norm]
      linarith [hHs₁ z.1 hT]
    · rw [hL₁second, hZero]
      exact mem_closedBall_self hr₁.le
  have hPL (z : ℝ × Z) (hz : z ∈ morseHeightWidthRegion H m 0 l mid) :
      Tendsto (fun t => Φ (P z, t)) atBot (𝓝 p) := by
    obtain ⟨hSrc, hZero⟩ := hCore₀ z hz
    have hS : L₀ (s₀ z.1, z.2) ∈ P₀.source := by
      rw [hPS] at hSrc
      exact hSrc.2
    have he : L₀ (s₀ z.1, z.2) = (0, (L₀ (s₀ z.1, z.2)).2) :=
      Prod.ext ((hL₀first _ _).trans hZero) rfl
    rw [hPEq, he]
    exact hBack _ (he ▸ hS)
  have hQL (z : ℝ × Z) (hz : z ∈ morseHeightWidthRegion H m 0 mid u) :
      Tendsto (fun t => Φ (Q z, t)) atTop (𝓝 q) := by
    obtain ⟨hSrc, hZero⟩ := hCore₁ z hz
    have hS : L₁ (s₁ z.1, z.2) ∈ P₁.source := by
      rw [hQS] at hSrc
      exact hSrc.2
    have he : L₁ (s₁ z.1, z.2) = ((L₁ (s₁ z.1, z.2)).1, 0) :=
      Prod.ext rfl ((hL₁second _ _).trans hZero)
    rw [hQEq, he]
    exact hForward _ (he ▸ hS)
  have hB₀L (z : ℝ × Z) (hz : z ∈ B₀.source) (hZero : z.2.1 = 0) :
      Tendsto (fun t => Φ (B₀ z, t)) atBot (𝓝 p) := by
    obtain ⟨r, hr, hSrc, _, he⟩ := hB₀Inv z hz
    have hL : L₀ (r, z.2) = (0, (L₀ (r, z.2)).2) := Prod.ext ((hL₀first _ _).trans hZero) rfl
    rw [he, hL]
    exact hBack _ (hL ▸ hSrc)
  have hB₁L (z : ℝ × Z) (hz : z ∈ B₁.source) (hZero : z.2.2 = 0) :
      Tendsto (fun t => Φ (B₁ z, t)) atTop (𝓝 q) := by
    obtain ⟨r, hr, hSrc, _, he⟩ := hB₁Inv z hz
    have hL : L₁ (r, z.2) = ((L₁ (r, z.2)).1, 0) := Prod.ext rfl ((hL₁second _ _).trans hZero)
    rw [he, hL]
    exact hForward _ (hL ▸ hSrc)
  have hmidP : (mid, (0 : Z)) ∈ P.source := (hCore₀ _ ⟨⟨hl.2.le.trans hmid.1.le, le_rfl⟩,
    mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩).1
  have hmidQ : (mid, (0 : Z)) ∈ Q.source := (hCore₁ _ ⟨⟨le_rfl, hmid.2.le.trans hu.1.le⟩,
    mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩).1
  have hmB₀ : (m, (0 : Z)) ∈ B₀.source := by
    have he := (hBridge₀ _ hmidP (hSPos mid hmid).1).1
    simpa [hmH, Qf, quadraticMorseFunction] using he
  have hmB₁ : (m, (0 : Z)) ∈ B₁.source := by
    have he := (hBridge₁ _ hmidQ (hSPos mid hmid).2).1
    simpa [hmH, Qf, quadraticMorseFunction] using he
  have hTimeUnique (y : M) (hy : f y ∈ Ioo (f p) (f q)) {t t' : ℝ}
      (he : f (Φ (x, t)) = f y) (he' : f (Φ (x, t')) = f y) : t = t' :=
    eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg
      (fun z hz => hPos z (hz.symm ▸ hy)) x he he'
  have hCOrbit (s : ℝ) (hs : (s, (0 : Z)) ∈ C.source) : ∃ t, C (s, 0) = Φ (x, t) := by
    obtain ⟨t, ht⟩ := hUnique _ ((hCB _ hs).mpr rfl) ((hCF _ hs).mpr rfl)
    exact ⟨-t, by rw [← ht, ← hAdd, add_neg_cancel, hZero]⟩
  have hAxis₀ : ∀ᶠ s in 𝓝 m, (s, 0) ∈ B₀.source ∧ (s, 0) ∈ C.source ∧ B₀ (s, 0) = C (s, 0) := by
    have hi : Tendsto (fun s : ℝ => (s, (0 : Z))) (𝓝 m) (𝓝 (m, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hi.eventually (B₀.open_source.eventually_mem hmB₀),
      hi.eventually (C.open_source.eventually_mem hCS), Ioo_mem_nhds hx.1 hmb]
      with s hs hc hsI
    obtain ⟨r, hr, _, hrH, he⟩ := hB₀Inv (s, 0) hs
    change s = f p + 1 * r ^ 2 + Qf 0 at hrH
    have hrSq : r ^ 2 = s - f p := by simp [Qf, quadraticMorseFunction] at hrH; linarith
    have hrEq : r = Real.sqrt (s - f p) := by rw [← hrSq, Real.sqrt_sq hr.le]
    have hB₀Orbit : ∃ t, B₀ (s, 0) = Φ (x, t) := by
      rw [he, hL₀axis, hrEq]
      exact hRay₀ s ⟨hsI.1, hsI.2.le⟩
    obtain ⟨t, ht⟩ := hB₀Orbit
    obtain ⟨u', hu'⟩ := hCOrbit s hc
    have hTime : t = u' := hTimeUnique (C (s, 0))
      (by rw [hCH _ hc]; exact ⟨hsI.1, hsI.2.trans hb⟩)
      ((congrArg f ht).symm.trans ((hB₀H _ hs).trans (hCH _ hc).symm)) (congrArg f hu').symm
    exact ⟨hs, hc, ht.trans (hTime.symm ▸ hu'.symm)⟩
  have hAxis₁ : ∀ᶠ s in 𝓝 m, (s, 0) ∈ B₁.source ∧ (s, 0) ∈ C.source ∧ B₁ (s, 0) = C (s, 0) := by
    have hi : Tendsto (fun s : ℝ => (s, (0 : Z))) (𝓝 m) (𝓝 (m, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hi.eventually (B₁.open_source.eventually_mem hmB₁),
      hi.eventually (C.open_source.eventually_mem hCS), Ioo_mem_nhds ham hx.2]
      with s hs hc hsI
    obtain ⟨r, hr, _, hrH, he⟩ := hB₁Inv (s, 0) hs
    change s = f q + (-1) * r ^ 2 + Qf 0 at hrH
    have hrSq : r ^ 2 = f q - s := by simp [Qf, quadraticMorseFunction] at hrH; linarith
    have hrEq : r = Real.sqrt (f q - s) := by rw [← hrSq, Real.sqrt_sq hr.le]
    have hB₁Orbit : ∃ t, B₁ (s, 0) = Φ (x, t) := by
      rw [he, hL₁axis, hrEq]
      exact hRay₁ s ⟨hsI.1.le, hsI.2⟩
    obtain ⟨t, ht⟩ := hB₁Orbit
    obtain ⟨u', hu'⟩ := hCOrbit s hc
    have hTime : t = u' := hTimeUnique (C (s, 0))
      (by rw [hCH _ hc]; exact ⟨ha.trans hsI.1, hsI.2⟩)
      ((congrArg f ht).symm.trans ((hB₁H _ hs).trans (hCH _ hc).symm)) (congrArg f hu').symm
    exact ⟨hs, hc, ht.trans (hTime.symm ▸ hu'.symm)⟩
  have hGerm₀ : ∀ᶠ z : ℝ × Z in 𝓝 (mid, 0), B₀ (H z.1 + Qf z.2, z.2) = P z := by
    have hCont := (hs₀s.continuousOn.continuousAt (s₀.open_source.mem_nhds
      (hs₀.symm ▸ mem_Iio.mpr hmid.2))).comp ((continuous_fst : Continuous (Prod.fst : ℝ × Z → ℝ)).continuousAt (x := (mid, 0)))
    filter_upwards [P.open_source.eventually_mem hmidP, hCont.eventually (Ioi_mem_nhds (hSPos mid hmid).1)]
      with z hz hp
    exact (hBridge₀ z hz hp).2
  have hGerm₁ : ∀ᶠ z : ℝ × Z in 𝓝 (mid, 0), B₁ (H z.1 + Qf z.2, z.2) = Q z := by
    have hCont := (hs₁s.continuousOn.continuousAt (s₁.open_source.mem_nhds
      (hs₁.symm ▸ mem_Ioi.mpr hmid.1))).comp ((continuous_fst : Continuous (Prod.fst : ℝ × Z → ℝ)).continuousAt (x := (mid, 0)))
    filter_upwards [Q.open_source.eventually_mem hmidQ, hCont.eventually (Ioi_mem_nhds (hSPos mid hmid).2)]
      with z hz hp
    exact (hBridge₁ z hz hp).2
  have hUniqueAt (y : M) (hy : f y = m)
      (hP : Tendsto (fun t => Φ (y, t)) atBot (𝓝 p))
      (hQ : Tendsto (fun t => Φ (y, t)) atTop (𝓝 q)) : y = x := by
    obtain ⟨t, ht⟩ := hUnique y hP hQ
    have hZeroT := eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg
      (fun z hz => hPos z (hz.symm ▸ hx)) y (congrArg f ht) ((congrArg f (hZero y)).trans hy)
    exact (hZero y).symm.trans (hZeroT ▸ ht)
  have hPp : P (0, 0) = p := by
    rw [hPEq, hs₀z]
    change P₀ (L₀ (0 : ℝ × Z)) = p
    rw [L₀.map_zero, hp₀]
  have hQq : Q (1, 0) = q := by
    rw [hQEq, hs₁z]
    change P₁ (L₁ (0 : ℝ × Z)) = q
    rw [L₁.map_zero, hq₁]
  have hSmooth (T : OpenPartialHomeomorph (ℝ × Z) M)
      (hT : T ∈ ({P, Q, B₀, B₁, C} : Set (OpenPartialHomeomorph (ℝ × Z) M))) :
      ContMDiffOn (J (ℝ × Z)) (J D) ∞ T T.source ∧
        ContMDiffOn (J D) (J (ℝ × Z)) ∞ T.symm T.target := by
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hP, hPi⟩
    · exact ⟨hQ, hQi⟩
    · exact ⟨hB₀, hB₀i⟩
    · exact ⟨hB₁, hB₁i⟩
    · exact ⟨hC, hCi⟩
  have hHeightReg (T : OpenPartialHomeomorph (ℝ × Z) M)
      (hT : T ∈ ({B₀, B₁, C} : Set (OpenPartialHomeomorph (ℝ × Z) M))) :
      ∀ z ∈ T.source, f (T z) = z.1 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl
    · exact hB₀H
    · exact hB₁H
    · exact hCH
  have hWide := exists_separable_morse_width_chart_from_wings f H hH.continuous hl.2 hmid.1 hmid.2 hu.1 hmH
      (fun t ht => (hLow t ht).2) (fun t ht => (hHigh t ht).1)
      P Q B₀ B₁ C hSmooth hPH hQH hHeightReg (fun z hz => (hCore₀ z hz).1) (fun z hz => (hCore₁ z hz).1)
      hGerm₀ hGerm₁ hAxis₀ hAxis₁
      (fun y => Tendsto (fun t => Φ (y, t)) atBot (𝓝 p)) (fun y => Tendsto (fun t => Φ (y, t)) atTop (𝓝 q))
      hCB hCF hB₀L hB₁L hPL hQL p q x hPp hQq hCx hpOut hqOut hUniqueAt
  exact ⟨l, hl, u, hu, hlH, huH, hWide⟩

end

end Uniruledness.AbelianCover
