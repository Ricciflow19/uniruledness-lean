import Uniruledness.AbelianCover.UniqueMorseConnectionOrthogonalDisk
import Uniruledness.AbelianCover.SeparableMorseTubeWithWideTerminalDisk
import Uniruledness.AbelianCover.MorseTerminalDiskReparametrization

/-! The escaping branches separate the extended negative disk
from the rest of the native connecting arc. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

section

variable {D M B : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- A separable chart along the orbit between two critical points, with
an orthogonal negative disk around the upper point of a prescribed depth. -/
def HasWideTerminalMorseTube
    (f : M → ℝ) (Φ : M × ℝ → M) (x p q : M) (k : ℝ) (w : B) (V' : Type)
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] : Prop :=
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  ∃ (l u : ℝ) (S : OpenPartialHomeomorph (ℝ × (OrthogonalTo w × V')) M),
    l < 0 ∧ 1 < u ∧
    ContMDiffOn (J (ℝ × (OrthogonalTo w × V'))) (J D) ∞ S S.source ∧
    ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V'))) ∞ S.symm S.target ∧
    (∀ z ∈ S.source, f (S z) = H z.1 + quadraticMorseFunction z.2) ∧
    S (0, 0) = p ∧ S (1, 0) = q ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, ∃ s, S (t, 0) = Φ (x, s)) ∧
    f q < H l ∧ H u < f p ∧ deriv H l < 0 ∧ deriv H u < 0 ∧
    {y ∈ S.target | mfderiv (J D) (J ℝ) f y = 0} = {p, q} ∧
    ∃ ε > 0, ∃ δ > 0,
      Icc l u ×ˢ ball (0 : OrthogonalTo w × V') ε ⊆ S.source ∧
      closedBall (1 : ℝ) δ ×ˢ (closedBall (0 : OrthogonalTo w) (Real.sqrt (f q - k)) ×ˢ
        closedBall (0 : V') δ) ⊆ S.source

end

variable {E V E' V' D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M] [IsManifold (J D) ∞ M]

set_option maxHeartbeats 18000000 in
/-- A unique connecting arc and the upper orthogonal disk
fit in a single separable neighborhood. The width at the
upper point is the square root of its height above the
prescribed level below the lower point. -/
theorem exists_wide_terminal_disk_chart_of_unique_morse_connection
    (f : M → ℝ) (hf : ContMDiff (J D) (J ℝ) ∞ f)
    (W : ∀ y : M, TangentSpace (J D) y)
    (Φ : M × ℝ → M) (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := J D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (J D) (J ℝ) f y (W y))
    {x p q : M} {d : ℝ} (hpq : f p < f q)
    (hFixed : ∀ t, Φ (p, t) = p)
    (hSlope : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (J D) (J ℝ) f y (W y))
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (c : OpenPartialHomeomorph M (E' × V'))
    (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    (hDisk : HasTransportedOrthogonalNegativeMorseDisk f W Φ x p q d c)
    {l u : ℝ} (hl : l < 0) (hu : 1 < u) (P : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hPS : Icc l u ×ˢ ({0} : Set (E × V)) ⊆ P.source)
    (hPs : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (hp : P (0, 0) = p) (hq : P (1, 0) = q)
    (hMiddle : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, P (s, 0) = Φ (x, t))
    (y₀ y₁ : M) (hEscape : ∃ t, f q < f (Φ (y₀, t)))
    (hLeft : ∀ s ∈ Ico l 0, ∃ t, P (s, 0) = Φ (y₀, t))
    (hRight : ∀ s ∈ Ioc 1 u, ∃ t, P (s, 0) = Φ (y₁, t))
    (w₀ : E') (hw₀ : ‖w₀‖ = 1) (L : (ℝ × (E × V)) ≃L[ℝ] (E' × V'))
    (hLaxis : ∀ t, L (t, 0) = (t • w₀, 0))
    (hLquad : ∀ t z, quadraticMorseFunction (L (t, z)) = -t ^ 2 + quadraticMorseFunction z)
    (hPGerm : (P : ℝ × (E × V) → M) =ᶠ[𝓝 ((1 : ℝ), 0)]
      fun z => c.symm (L (connectingOrbitTerminalRadius (f p) (f q) z.1, z.2)))
    {k : ℝ} (hk : k ∈ Ioo d (f p)) :
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    (∀ z ∈ P.source, f (P z) = H z.1 + quadraticMorseFunction z.2) →
    ∃ S : OpenPartialHomeomorph (ℝ × (OrthogonalTo w₀ × V')) M,
      ContMDiffOn (J (ℝ × (OrthogonalTo w₀ × V'))) (J D) ∞ S S.source ∧
      ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w₀ × V'))) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = H z.1 + quadraticMorseFunction z.2) ∧
      (∀ t ∈ Icc l u, (t, (0 : OrthogonalTo w₀ × V')) ∈ S.source ∧ S (t, 0) = P (t, 0)) ∧
      {y ∈ S.target | mfderiv (J D) (J ℝ) f y = 0} = {p, q} ∧
      ∃ ε > 0, ∃ δ > 0,
        Icc l u ×ˢ ball (0 : OrthogonalTo w₀ × V') ε ⊆ S.source ∧
        closedBall (1 : ℝ) δ ×ˢ (closedBall (0 : OrthogonalTo w₀) (Real.sqrt (f q - k)) ×ˢ
          closedBall (0 : V') δ) ⊆ S.source := by
  dsimp only
  intro hPH
  obtain ⟨w, hw, r, hr, hDepth, _, ⟨tW, hW⟩, hSeeds, hBoxes⟩ := hDisk.exists_separable_quadratic_box
  let seed (v : E') := c.symm (r • v, (0 : V'))
  have hSeedHeight (v : E') (hv : ‖v‖ = 1) : f (seed v) = f q - r ^ 2 := by
    have hSrc := (hSeeds v (mem_sphere_zero_iff_norm.mpr hv)).1
    rw [hHeight _ (c.map_target hSrc), c.right_inv hSrc, quadraticMorseFunction,
      norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]
    simp [sub_eq_add_neg]
  have hSeedEq (v v' : E') (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (t t' : ℝ)
      (he : Φ (seed v, t) = Φ (seed v', t')) : v = v' := by
    have hSame : Φ (seed v, t - t') = seed v' := by
      rw [sub_eq_add_neg, hAdd, he, ← hAdd, add_neg_cancel, hZero]
    have hTime : t - t' = 0 :=
      eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg
        (fun z hz => hSlope z (hz.symm ▸ ⟨hDepth, sub_lt_self _ (sq_pos_of_pos hr)⟩))
        (seed v) ((congrArg f hSame).trans (hSeedHeight v' hv'))
        ((congrArg f (hZero _)).trans (hSeedHeight v hv))
    rw [hTime, hZero] at hSame
    have h := c.symm.injOn (hSeeds v (mem_sphere_zero_iff_norm.mpr hv)).1
      (hSeeds v' (mem_sphere_zero_iff_norm.mpr hv')).1 hSame
    exact smul_right_injective E' hr.ne' (congrArg Prod.fst h)
  let α := connectingOrbitTerminalRadius (f p) (f q)
  have hα : Continuous α := (contDiff_connectingOrbitTerminalRadius _ _).continuous
  have hNear : ∀ᶠ t in 𝓝 (1 : ℝ), P (t, 0) = c.symm (α t • w₀, 0) ∧ |α t| < r := by
    have h₀ : |α 1| < r := by simp [α, connectingOrbitTerminalRadius_one, hr]
    have hCont : Tendsto (fun t : ℝ => (t, (0 : E × V))) (𝓝 1) (𝓝 ((1 : ℝ), 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hCont.eventually hPGerm, hα.abs.continuousAt.eventually (Iio_mem_nhds h₀)] with t ht ht'
    exact ⟨ht.trans (congrArg c.symm (hLaxis _)), ht'⟩
  obtain ⟨δ₀, hδ₀, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let η := min (δ₀ / 2) (min (1 / 2) ((u - 1) / 2))
  have hη : 0 < η := lt_min (half_pos hδ₀) (lt_min (by norm_num) (half_pos (sub_pos.mpr hu)))
  have hηδ : η < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hηHalf : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηU : η ≤ (u - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let sL := 1 - η
  let sR := 1 + η
  have hsL : sL ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [sL]; linarith, sub_lt_self _ hη⟩
  have hsR : sR ∈ Ioc (1 : ℝ) u := ⟨lt_add_of_pos_right _ hη, by dsimp [sR]; linarith [hu]⟩
  have hsLB : sL ∈ ball (1 : ℝ) δ₀ := by
    rw [mem_ball, Real.dist_eq, show sL - 1 = -η by dsimp [sL]; ring, abs_neg, abs_of_nonneg hη.le]
    exact hηδ
  have hsRB : sR ∈ ball (1 : ℝ) δ₀ := by
    rw [mem_ball, Real.dist_eq, show sR - 1 = η by dsimp [sR]; ring, abs_of_nonneg hη.le]
    exact hηδ
  have hRay (v : E') (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 < a) (haR : a ≤ r) :
      ∃ τ, Φ (seed v, τ) = c.symm (a • v, 0) := by
    let τ := Real.log (r / a)
    have hτ : 0 ≤ τ := Real.log_nonneg (one_le_div ha |>.mpr haR)
    have hExp : Real.exp (-τ) * r = a := by
      dsimp [τ]
      rw [Real.exp_neg, Real.exp_log (div_pos hr ha), inv_div, div_mul_cancel₀ _ hr.ne']
    refine ⟨τ, ?_⟩
    change Φ (c.symm (r • v, 0), τ) = _
    rw [(hSeeds v (mem_sphere_zero_iff_norm.mpr hv)).2 τ hτ, smul_smul, hExp]
  obtain ⟨tL, htL⟩ := hMiddle sL hsL
  have hLPos : 0 < α sL := connectingOrbitTerminalRadius_pos hpq hsL.2
  have hLsmall := (hBall hsLB).2
  rw [abs_of_pos hLPos] at hLsmall
  obtain ⟨uL, huL⟩ := hRay w₀ hw₀ hLPos hLsmall.le
  have hwEq : w₀ = w := by
    apply hSeedEq w₀ w hw₀ hw (uL - tL) tW
    have hSeedLeft : Φ (seed w₀, uL) = Φ (x, tL) :=
      huL.trans ((hBall hsLB).1.symm.trans htL)
    calc
      Φ (seed w₀, uL - tL) = Φ (Φ (seed w₀, uL), -tL) := by rw [← hAdd, sub_eq_add_neg]
      _ = x := by rw [hSeedLeft, ← hAdd, add_neg_cancel, hZero]
      _ = Φ (seed w, tW) := hW.symm
  subst w
  obtain ⟨tR, htR⟩ := hRight sR hsR
  have hRNeg : α sR < 0 := connectingOrbitTerminalRadius_neg hpq hsR.1
  have hRsmall := (hBall hsRB).2
  rw [abs_of_neg hRNeg] at hRsmall
  obtain ⟨uR, huR⟩ := hRay (-w₀) (by rw [norm_neg, hw₀]) (neg_pos.mpr hRNeg) hRsmall.le
  have hOpp : Φ (seed (-w₀), uR) = Φ (y₁, tR) := by
    rw [huR, smul_neg, neg_smul, neg_neg, ← (hBall hsRB).1, htR]
  obtain ⟨εQ, hεQ, ρQ, hρQ, Q, hQS, hQs, hQi, _, hQHeight, hQGerm, hQLimits⟩ := hBoxes k hk
  obtain ⟨P', Q', hP's, hP'i, hQ's, hQ'i, hP'axis, hQ'disk, hP'H, hQ'H, hGerm⟩ :=
    exists_reparametrized_terminal_morse_disk_charts f hpq P hPs hPi c w₀ hw₀ L hLaxis hLquad hPGerm
      Q hQs hQi hQGerm hQHeight hPH
  let R := Real.sqrt (f q - k)
  have hQ'B : ({1} : Set ℝ) ×ˢ (closedBall (0 : OrthogonalTo w₀) R ×ˢ ({0} : Set V')) ⊆ Q'.source := by
    rintro ⟨s, v, z⟩ ⟨hs, hv, hz⟩
    change s = 1 at hs
    change z = 0 at hz
    subst s z
    exact ((hQ'disk (v, 0)).1).mpr (hQS ⟨mem_closedBall_self hεQ.le, hv, mem_closedBall_self hρQ.le⟩)
  have hP'A : Icc l u ×ˢ ({0} : Set (OrthogonalTo w₀ × V')) ⊆ P'.source := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    change z = 0 at hz
    subst z
    exact (hP'axis s).1.mpr (hPS ⟨hs, mem_singleton _⟩)
  have hSep (t : ℝ) (ht : t ∈ Icc l u) (v : OrthogonalTo w₀) (hv : v ∈ closedBall 0 R)
      (he : P' (t, 0) = Q' (1, (v, 0))) : v = 0 := by
    by_contra hv₀
    have hEq : P (t, 0) = Q (0, (v, 0)) :=
      (hP'axis t).2.symm.trans (he.trans (hQ'disk (v, 0)).2)
    obtain ⟨hTop, hNotBot, τ, hFlowDisk⟩ := hQLimits v hv₀ (mem_closedBall_zero_iff.mp hv)
    rw [← hEq] at hTop hNotBot hFlowDisk
    by_cases hNeg : t < 0
    · obtain ⟨s, hs⟩ := hLeft t ⟨ht.1, hNeg⟩
      have hLim := (tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd y₀ q s).mp (hs ▸ hTop)
      obtain ⟨a, ha⟩ := hEscape
      have hMono := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg y₀
      obtain ⟨b, hba, hb⟩ := ((eventually_ge_atTop a).and
        ((hf.continuous.continuousAt.tendsto.comp hLim).eventually (Iio_mem_nhds ha))).exists
      exact hb.not_ge (hMono hba)
    by_cases hZeroT : t = 0
    · rw [hZeroT, hp] at hNotBot
      exact hNotBot (by simpa only [hFixed] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => p) atBot (𝓝 p)))
    by_cases hMid : t < 1
    · obtain ⟨s, hs⟩ := hMiddle t ⟨lt_of_le_of_ne (le_of_not_gt hNeg) (Ne.symm hZeroT), hMid⟩
      rw [hs] at hNotBot
      exact hNotBot ((tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd x p s).mpr hP)
    by_cases hOne : t = 1
    · have hvQ : (0, (v, (0 : V'))) ∈ Q.source :=
        (hQ'disk (v, 0)).1.mp (hQ'B ⟨mem_singleton _, hv, mem_singleton _⟩)
      rw [hOne, hq] at hEq
      have hH := (congrArg f hEq).trans (hQHeight _ hvQ)
      simp [quadraticMorseFunction] at hH
      exact hv₀ hH
    · obtain ⟨s, hs⟩ := hRight t ⟨lt_of_le_of_ne (le_of_not_gt hMid) (Ne.symm hOne), ht.2⟩
      let j : E' := ‖v‖⁻¹ • (v : E')
      have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
      have hj : ‖j‖ = 1 := by
        change ‖‖v‖⁻¹ • (v : E')‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le)]
        exact inv_mul_cancel₀ hV.ne'
      have hSame : Φ (seed j, τ + (tR - s)) = Φ (seed (-w₀), uR) := by
        rw [hAdd, ← hFlowDisk, hs, ← hAdd, hOpp, show s + (tR - s) = tR by ring]
      have hjOpp := hSeedEq j (-w₀) hj (by rw [norm_neg, hw₀]) _ _ hSame
      have hOrth : ⟪w₀, j⟫_ℝ = 0 := by
        change ⟪w₀, ‖v‖⁻¹ • (v : E')⟫_ℝ = 0
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property, mul_zero]
      have hSelf : ⟪w₀, w₀⟫_ℝ = 0 := by
        rw [hjOpp, inner_neg_right, neg_eq_zero] at hOrth
        exact hOrth
      exact (norm_ne_zero_iff.mp (hw₀.trans_ne one_ne_zero)) (inner_self_eq_zero.mp hSelf)
  obtain ⟨S, hS, hSi, hSH, hAxis, _, hCrit, ε, hε, δ, hδ, hThin, hWide⟩ :=
    exists_separable_morse_tube_with_wide_terminal_disk f hf p q hpq hl hu (Real.sqrt_nonneg _)
      P' Q' hP's hP'i hQ's hQ'i hP'A hQ'B ((hP'axis 0).2.trans hp) ((hP'axis 1).2.trans hq)
      hGerm hSep hP'H hQ'H
  exact ⟨S, hS, hSi, hSH, fun t ht => ⟨(hAxis t ht).1, (hAxis t ht).2.trans (hP'axis t).2⟩,
    hCrit, ε, hε, δ, hδ, hThin, hWide⟩

end

end Uniruledness.AbelianCover
