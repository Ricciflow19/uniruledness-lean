import Uniruledness.AbelianCover.TransportedNegativeMorseSectors
import Uniruledness.AbelianCover.QuadraticMorseAxisSplitting
import Uniruledness.AbelianCover.MorseGradientAsymptoticAxes
import Mathlib.Topology.MetricSpace.Thickening

/-! The negative directions perpendicular to a unique incoming
trajectory extend through the lower critical height. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

/-- A transported quadratic chart containing the disk normal to the
unique incoming ray, down to every level in the lower window. -/
def HasTransportedOrthogonalNegativeMorseDisk
    (f : M → ℝ) (W : ∀ y : M, TangentSpace (J D) y)
    (Φ : M × ℝ → M) (x p q : M) (d : ℝ) (c : OpenPartialHomeomorph M (E × V)) : Prop :=
    ∃ (w : E) (r : ℝ), ‖w‖ = 1 ∧ 0 < r ∧ f p < f q - r ^ 2 ∧
      (r • w, (0 : V)) ∈ c.target ∧ (∃ t, Φ (c.symm (r • w, 0), t) = x) ∧
      Tendsto (fun t => Φ (c.symm (r • w, 0), t)) atBot (𝓝 p) ∧
      (∀ v ∈ sphere (0 : E) 1, (r • v, (0 : V)) ∈ c.target ∧
        ∀ t ≥ 0, Φ (c.symm (r • v, 0), t) = c.symm (Real.exp (-t) • (r • v), 0)) ∧
      ∀ k ∈ Ioo d (f p), ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
        (closedBall (0 : E) r ∪ {v : E | ‖v‖ ≤ Real.sqrt (f q - k) ∧ v ∈ (ℝ ∙ w)ᗮ}) ×ˢ
          closedBall (0 : V) ρ ⊆ T.source ∧
        ContMDiffOn (J (E × V)) (J D) ∞ T T.source ∧
        ContMDiffOn (J D) (J (E × V)) ∞ T.symm T.target ∧ T 0 = q ∧
        (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f q) z) ∧
        (T : E × V → M) =ᶠ[𝓝 0] c.symm ∧
        (∀ z ∈ T.source, MorseDiskChartAlignedAt T W z) ∧
        ∀ v : E, v ≠ 0 → ‖v‖ ≤ Real.sqrt (f q - k) → v ∈ (ℝ ∙ w)ᗮ →
          Tendsto (fun t => Φ (T (v, 0), t)) atTop (𝓝 q) ∧
          (¬ Tendsto (fun t => Φ (T (v, 0), t)) atBot (𝓝 p)) ∧
          ∃ t, T (v, 0) = Φ (c.symm (r • (‖v‖⁻¹ • v), 0), t)

set_option maxHeartbeats 10500000 in
/-- Near the upper point, the unique connection occupies one
descending direction. Its orthogonal disk has a quadratic chart
extending all the way to any selected level below the lower point. -/
theorem exists_transported_orthogonal_negative_disk_of_unique_morse_connection
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (W : ∀ y : M, TangentSpace (J D) y)
    (hW : ContMDiff (J D) ((J D).prod (J D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((J D).prod R) (J D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := J D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (J D) R f y (W y))
    {x p q : M} {d : ℝ} (hCompact : IsCompact (f ⁻¹' Icc d (f q)))
    (hd : d < f p) (hx : f x ∈ Ioo (f p) (f q))
    (hFixed : ∀ t, Φ (p, t) = p)
    (hSlope : ∀ y, f y ∈ Icc d (f q) → y ≠ p → y ≠ q → (0 : ℝ) < mfderiv (J D) R f y (W y))
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q))
    (hUnique : ∀ y, Tendsto (fun t => Φ (y, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) → ∃ t, Φ (y, t) = x)
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (J D) (J (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    (h₀ : c q = 0) (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    HasTransportedOrthogonalNegativeMorseDisk f W Φ x p q d c := by
  unfold HasTransportedOrthogonalNegativeMorseDisk
  obtain ⟨r, hr, hrDepth, hSeed, hSector⟩ := exists_transported_negative_morse_sectors_below_critical_height
    f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hCompact hd (hx.1.trans hx.2) hFixed hSlope
    c hc hci h₀ hHeight hU hqU hUS hMatch
  have hQFixed (t : ℝ) : Φ (q, t) = q := by
    have hWq := (hMatch q hqU).trans (morseChartGradientField_eq_zero_at_center c h₀)
    have he : (fun t => Φ (q, t)) = fun _ : ℝ => q :=
      isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hW.of_le (by simp))
        (hFlow q) (isMIntegralCurve_const hWq) (hZero q)
    exact congrFun he t
  have hModel := morseGradientFlow_eq_quadratic_in_chart_interval c hci W hW Φ hZero hFlow hMatch
  have hAxis := eventually_morseGradientFlow_on_negative_axis c Φ hZero hAdd hU hUS
    (fun z {_ _} => hModel z) hqU h₀ hQ
  have hCc := (c.continuousAt (hUS hqU)).tendsto.comp hQ
  have hCc₀ : Tendsto (fun t => c (Φ (x, t))) atTop (𝓝 0) := h₀ ▸ hCc
  have hSmall : ∀ᶠ t in atTop, ‖(c (Φ (x, t))).1‖ < r := by
    have hNear := hCc₀.eventually (Metric.ball_mem_nhds (0 : E × V) hr)
    filter_upwards [hNear] with t ht
    have h : ‖c (Φ (x, t))‖ < r := mem_ball_zero_iff.mp ht
    rw [Prod.norm_def] at h
    exact (le_max_left _ _).trans_lt h
  obtain ⟨t, hU₁, hAxis₁, hSmall₁⟩ := ((hQ.eventually (hU.eventually_mem hqU)).and (hAxis.and hSmall)).exists
  let y := Φ (x, t)
  have hy : y ∈ c.source := hUS hU₁
  have hyq : y ≠ q := by
    intro he
    have hUndo : Φ (y, -t) = x := by
      change Φ (Φ (x, t), -t) = x
      rw [← hAdd, add_neg_cancel, hZero]
    exact hx.2.ne (congrArg f (hUndo.symm.trans ((congrArg (fun z => Φ (z, -t)) he).trans (hQFixed _))))
  have hv₀ : (c y).1 ≠ 0 := fun h => hyq (c.injOn hy (hUS hqU) ((Prod.ext h hAxis₁).trans h₀.symm))
  let m := ‖(c y).1‖
  have hm : 0 < m := norm_pos_iff.mpr hv₀
  let w : E := m⁻¹ • (c y).1
  have hw : ‖w‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne']
  have hwS : w ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hw
  have hmw : m • w = (c y).1 := by rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  let s := Real.log (r / m)
  have hs : 0 ≤ s := Real.log_nonneg ((le_div_iff₀ hm).mpr (by linarith [hSmall₁]))
  have hExp : Real.exp (-s) * r = m := by
    dsimp [s]
    rw [Real.exp_neg, Real.exp_log (div_pos hr hm), inv_div, div_mul_cancel₀ _ hr.ne']
  let seed (v : E) := c.symm (r • v, (0 : V))
  have hWy : Φ (seed w, s) = y := by
    rw [(hSeed w hwS).2.2 s hs, smul_smul, hExp, hmw, ← hAxis₁, Prod.mk.eta, c.left_inv hy]
  have hWx : Φ (seed w, s - t) = x := by
    rw [sub_eq_add_neg, hAdd, hWy]
    change Φ (Φ (x, t), -t) = x
    rw [← hAdd, add_neg_cancel, hZero]
  have hLevel (v : E) (hv : v ∈ sphere (0 : E) 1) : f (seed v) = f q - r ^ 2 := by
    have hT := (hSeed v hv).1
    rw [hHeight _ (c.map_target hT), c.right_inv hT, quadraticMorseFunction, norm_smul,
      Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hv, mul_one]
    simp [sub_eq_add_neg]
  have hAvoid (v : E) (hv : v ∈ sphere (0 : E) 1) (hvw : v ≠ w) :
      ¬ Tendsto (fun t => Φ (seed v, t)) atBot (𝓝 p) := by
    intro hLim
    obtain ⟨τ, hVx⟩ := hUnique (seed v) hLim (hSeed v hv).2.1
    have he : Φ (seed v, τ - (s - t)) = seed w := by
      rw [sub_eq_add_neg, hAdd, hVx, ← hWx, ← hAdd, add_neg_cancel, hZero]
    have hSlope' (z : M) (hz : f z = f q - r ^ 2) :
        (0 : ℝ) < mfderiv (J D) R f z (W z) := by
      have hrSquare := sq_pos_of_pos hr
      exact hSlope z (hz.symm ▸ ⟨(hd.trans hrDepth).le, sub_le_self _ hrSquare.le⟩)
        (fun hp' => by rw [hp'] at hz; linarith)
        (fun hq' => by rw [hq'] at hz; linarith)
    have hTime : τ - (s - t) = 0 :=
      eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg hSlope' (seed v)
        ((congrArg f he).trans (hLevel w hwS)) ((congrArg f (hZero _)).trans (hLevel v hv))
    rw [hTime, hZero] at he
    have hVector : r • v = r • w := congrArg Prod.fst
      (c.symm.injOn (hSeed v hv).1 (hSeed w hwS).1 he)
    exact hvw (smul_right_injective E hr.ne' hVector)
  have hWP : Tendsto (fun t => Φ (seed w, t)) atBot (𝓝 p) :=
    (tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd (seed w) p (s - t)).mp (hWx.symm ▸ hP)
  refine ⟨w, r, hw, hr, hrDepth, (hSeed w hwS).1, ⟨s - t, hWx⟩, hWP,
    fun v hv => ⟨(hSeed v hv).1, (hSeed v hv).2.2⟩, fun k hk => ?_⟩
  let K := sphere (0 : E) 1 ∩ {v : E | ⟪w, v⟫_ℝ = 0}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_eq (innerSL ℝ w).continuous continuous_const)
  have hKS : K ⊆ sphere (0 : E) 1 := inter_subset_left
  have hNo (v : E) (hv : v ∈ K) : ¬ Tendsto (fun t => Φ (seed v, t)) atBot (𝓝 p) :=
    hAvoid v hv.1 (fun he => (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero))
      (inner_self_eq_zero.mp (he ▸ hv.2)))
  obtain ⟨ρ, hρ, T, hT, hTs, hTi, hTc, hTF, hGerm, hAligned, hLimits⟩ := hSector K hK hKS hNo k hk
  have hPolar (v : E) (hv₀ : v ≠ 0) (hv : ‖v‖ ≤ Real.sqrt (f q - k)) (hvO : v ∈ (ℝ ∙ w)ᗮ) :
      ∃ s ∈ Ioc (0 : ℝ) (Real.sqrt (f q - k)), ∃ j ∈ K, s • j = v := by
    let n := ‖v‖
    let j := n⁻¹ • v
    have hN : 0 < n := norm_pos_iff.mpr hv₀
    have hj : j ∈ K := by
      refine ⟨mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le), inv_mul_cancel₀ hN.ne']
      · have hvInner : ⟪w, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvO
        change ⟪w, n⁻¹ • v⟫_ℝ = 0
        rw [real_inner_smul_right, hvInner, mul_zero]
    refine ⟨n, ⟨hN, hv⟩, j, hj, ?_⟩
    change n • (n⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  refine ⟨ρ, hρ, T, ?_, hTs, hTi, hTc, hTF, hGerm, hAligned, ?_⟩
  · rintro ⟨v, u⟩ ⟨hv, hu⟩
    apply hT
    refine ⟨?_, hu⟩
    rcases hv with hv | ⟨hv, hvO⟩
    · exact Or.inl hv
    by_cases hv₀ : v = 0
    · exact Or.inl (hv₀.symm ▸ mem_closedBall_self hr.le)
    · obtain ⟨s, hs, j, hj, rfl⟩ := hPolar v hv₀ hv hvO
      exact Or.inr ⟨(s, j), ⟨⟨hs.1.le, hs.2⟩, hj⟩, rfl⟩
  · intro v hv₀ hv hvO
    obtain ⟨s, hs, j, hj, rfl⟩ := hPolar v hv₀ hv hvO
    have hL := hLimits j hj s hs
    have hjN := mem_sphere_zero_iff_norm.mp hj.1
    have he : ‖s • j‖⁻¹ • (s • j) = j := by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, hjN, mul_one, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
    rwa [he]

omit [FiniteDimensional ℝ D] [IsManifold (J D) ∞ M] [T2Space M] in
set_option maxHeartbeats 8500000 in
/-- An arbitrarily deep orthogonal disk supplies an actual open
longitudinal strip of that negative transverse radius at the upper point. -/
theorem HasTransportedOrthogonalNegativeMorseDisk.exists_separable_quadratic_box
    {f : M → ℝ} {W : ∀ y : M, TangentSpace (J D) y}
    {Φ : M × ℝ → M} {x p q : M} {d : ℝ} {c : OpenPartialHomeomorph M (E × V)}
    (hDisk : HasTransportedOrthogonalNegativeMorseDisk f W Φ x p q d c) :
    ∃ (w : E) (hw : ‖w‖ = 1) (r : ℝ), 0 < r ∧ f p < f q - r ^ 2 ∧
      (r • w, (0 : V)) ∈ c.target ∧
      (∃ t, Φ (c.symm (r • w, 0), t) = x) ∧
      (∀ v ∈ sphere (0 : E) 1, (r • v, (0 : V)) ∈ c.target ∧
        ∀ t ≥ 0, Φ (c.symm (r • v, 0), t) = c.symm (Real.exp (-t) • (r • v), 0)) ∧
      ∀ k ∈ Ioo d (f p), ∃ ε > 0, ∃ ρ > 0,
        ∃ S : OpenPartialHomeomorph (ℝ × (OrthogonalTo w × V)) M,
          closedBall (0 : ℝ) ε ×ˢ (closedBall (0 : OrthogonalTo w) (Real.sqrt (f q - k)) ×ˢ
            closedBall (0 : V) ρ) ⊆ S.source ∧
          ContMDiffOn (J (ℝ × (OrthogonalTo w × V))) (J D) ∞ S S.source ∧
          ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V))) ∞ S.symm S.target ∧ S 0 = q ∧
          (∀ z ∈ S.source, f (S z) = f q - z.1 ^ 2 + quadraticMorseFunction z.2) ∧
          ((S : ℝ × (OrthogonalTo w × V) → M) =ᶠ[𝓝 0]
            fun z => c.symm (negativeMorseAxisLinearEquiv w hw z)) ∧
          ∀ v : OrthogonalTo w, v ≠ 0 → ‖v‖ ≤ Real.sqrt (f q - k) →
            Tendsto (fun t => Φ (S (0, (v, 0)), t)) atTop (𝓝 q) ∧
            (¬ Tendsto (fun t => Φ (S (0, (v, 0)), t)) atBot (𝓝 p)) ∧
            ∃ t, S (0, (v, 0)) = Φ (c.symm (r • (‖v‖⁻¹ • (v : E)), 0), t) := by
  obtain ⟨w, r, hw, hr, hrDepth, hR, hOrbit, _, hSeeds, hChart⟩ := hDisk
  refine ⟨w, hw, r, hr, hrDepth, hR, hOrbit, hSeeds, fun k hk => ?_⟩
  obtain ⟨ρ, hρ, T, hDom, hTs, hTi, hTq, hTH, hGerm, _, hLimits⟩ := hChart k hk
  let L := negativeMorseAxisLinearEquiv (V := V) w hw
  let P := L.toHomeomorph.toOpenPartialHomeomorph
  let S := P.trans T
  let A := ({0} : Set ℝ) ×ˢ (closedBall (0 : OrthogonalTo w) (Real.sqrt (f q - k)) ×ˢ closedBall (0 : V) ρ)
  have hA : IsCompact A := isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hL (v : OrthogonalTo w × V) : L (0, v) = (v.1.val, v.2) := by
    change (unitAxisLinearEquiv w hw (0, v.1), v.2) = _
    simp [unitAxisLinearEquiv_apply]
  have hAS : A ⊆ S.source := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    change t = 0 at ht
    subst t
    refine ⟨mem_univ _, ?_⟩
    change L (0, v) ∈ T.source
    rw [hL]
    exact hDom ⟨Or.inr ⟨mem_closedBall_zero_iff.mp hv.1, v.1.property⟩, hv.2⟩
  obtain ⟨ε, hε, hThick⟩ := hA.exists_cthickening_subset_open S.open_source hAS
  have hBox : closedBall (0 : ℝ) ε ×ˢ (closedBall (0 : OrthogonalTo w) (Real.sqrt (f q - k)) ×ˢ
      closedBall (0 : V) ρ) ⊆ S.source := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    apply hThick
    apply mem_cthickening_of_dist_le (t, v) (0, v) ε A ⟨mem_singleton _, hv⟩
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using mem_closedBall.mp ht
  have hS : ContMDiffOn (J (ℝ × (OrthogonalTo w × V))) (J D) ∞ S S.source :=
    hTs.comp L.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hSi : ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V))) ∞ S.symm S.target :=
    L.symm.contDiff.contMDiff.comp_contMDiffOn (hTi.mono inter_subset_left)
  have hS₀ : S 0 = q := by
    change T (L 0) = q
    rw [map_zero, hTq]
  refine ⟨ε, hε, ρ, hρ, S, hBox, hS, hSi, hS₀, ?_, ?_, ?_⟩
  · rintro ⟨t, v⟩ hz
    have hLT : L (t, v) ∈ T.source := hz.2
    change f (T (L (t, v))) = _
    rw [hTH _ hLT]
    change f q + quadraticMorseFunction (negativeMorseAxisLinearEquiv w hw (t, v)) =
      f q - t ^ 2 + quadraticMorseFunction v
    rw [quadraticMorseFunction_negative_axis]
    ring
  · have hNear : Tendsto L (𝓝 (0 : ℝ × (OrthogonalTo w × V))) (𝓝 (0 : E × V)) := by
      have h := (L.continuous.continuousAt (x := (0 : ℝ × (OrthogonalTo w × V)))).tendsto
      rwa [map_zero] at h
    exact hNear.eventually hGerm
  · intro v hv₀ hv
    have hv₀' : (v : E) ≠ 0 := fun he => hv₀ (Subtype.ext he)
    have hEq : S (0, (v, 0)) = T ((v : E), 0) := congrArg T (hL (v, 0))
    rw [hEq]
    exact hLimits v hv₀' hv v.property

end

end Uniruledness.AbelianCover
