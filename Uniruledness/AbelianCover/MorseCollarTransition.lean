import Uniruledness.AbelianCover.MorseChartHeightLift
import Uniruledness.AbelianCover.MorseRadiusCutoff
import Uniruledness.AbelianCover.QuadraticMorseCollarPath
import Uniruledness.AbelianCover.ExteriorHeightFlow

/-! Across a Morse critical level, the exterior flow agrees with the exact collar coordinates. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H] in
/-- Strict separation of the absolute height from the squared
radius forces both sphere directions to be defined. -/
theorem mem_nonzeroDirections_of_height_lt_radius (z : F × H)
    (hz : |quadraticMorseFunction z| < quadraticMorseSquaredRadius z) :
    z ∈ quadraticMorseNonzeroDirections F H := by
  change z.1 ≠ 0 ∧ z.2 ≠ 0
  constructor
  · intro h
    simp [quadraticMorseFunction, quadraticMorseSquaredRadius, h,
      abs_of_nonneg (sq_nonneg ‖z.2‖)] at hz
  · intro h
    simp [quadraticMorseFunction, quadraticMorseSquaredRadius, h,
      abs_of_nonneg (sq_nonneg ‖z.1‖)] at hz

set_option maxHeartbeats 5600000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The explicit Morse collar path integrates any field agreeing
with the pushed-forward unit-height field on that path. -/
theorem morseCollarPath_isMIntegralCurveOn
    (e : OpenPartialHomeomorph M (F × H))
    (hei : ContMDiffOn (Model (F × H)) (Model E) ∞ e.symm e.target)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (R a : ℝ) (p : sphere (0 : F) 1) (q : sphere (0 : H) 1) (S : Set ℝ)
    (hData : ∀ t ∈ S, let z := quadraticMorseCollarPath R p q (a + t)
      |a + t| < R ∧ z ∈ e.target ∧
        W (e.symm z) = mfderiv (Model (F × H)) (Model E) e.symm z (quadraticMorseHeightField z)) :
    IsMIntegralCurveOn (I := Model E)
      (fun t => e.symm (quadraticMorseCollarPath R p q (a + t))) W S := by
  intro t ht
  obtain ⟨hTime, hT, hW⟩ := hData t ht
  let z := quadraticMorseCollarPath R p q (a + t)
  have hPath : HasDerivAt (fun s => quadraticMorseCollarPath R p q (a + s))
      (quadraticMorseHeightField z) t := by
    simpa only [z, one_smul, Function.comp_def] using
      (quadraticMorseCollarPath_hasDerivAt R p q hTime).scomp t ((hasDerivAt_id t).const_add a)
  have hPathM : HasMFDerivAt (Model ℝ) (Model (F × H))
      (fun s => quadraticMorseCollarPath R p q (a + s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (quadraticMorseHeightField z)) := by
    apply hasMFDerivAt_iff_hasFDerivAt.mpr
    exact hPath.hasFDerivAt
  have hInv := ((hei.contMDiffAt (e.open_target.mem_nhds hT)).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hComp := HasMFDerivAt.comp t hInv hPathM
  apply (hComp.congr_mfderiv ?_).hasMFDerivWithinAt
  change (mfderiv (Model (F × H)) (Model E) e.symm z).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (quadraticMorseHeightField z)) =
    (1 : ℝ →L[ℝ] ℝ).smulRight (W (e.symm z))
  apply ContinuousLinearMap.ext
  intro v
  let L : (F × H) →L[ℝ] E := mfderiv (Model (F × H)) (Model E) e.symm z
  have hVal : W (e.symm z) = L (quadraticMorseHeightField z) := hW
  change L (((1 : ℝ →L[ℝ] ℝ).smulRight (quadraticMorseHeightField z)) v) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight (W (e.symm z))) v
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, map_smul, hVal]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
  [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A Morse chart in a compact band with one possible critical point admits a
smooth ambient transition of the exteriors. On its overlap with the chart, the
transition holds squared radius and the two sphere parameters fixed. -/
theorem exists_morseCollar_ambientDiffeomorph_asymmetric (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f) {c : ℝ}
    (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model E) (Model (F × H)) ∞ e e.source)
    (hei : ContMDiffOn (Model (F × H)) (Model E) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u a b r R εInner εOuter Rmax : ℝ}
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hr : 0 < r) (hεInner : 0 < εInner) (hεOuter : 0 < εOuter)
    (hR : R + εOuter < Rmax) (hMax : Rmax < r ^ 2)
    (hChart : ball (0 : F × H) r ⊆ e.target)
    (hSafe : ∀ h ∈ Icc l u, |h - c| < R - εInner)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model E) (Model ℝ) f x ≠ 0) :
    ∃ ρ : M → ℝ, ContMDiff (Model E) (Model ℝ) ∞ ρ ∧
      (∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ Rmax →
        ρ x = quadraticMorseSquaredRadius (e x)) ∧
      (∀ x, ρ x < Rmax → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x)) ∧
      ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
        (∀ x, f x = a ∧ R < ρ x ↔ f (D x) = b ∧ R < ρ (D x)) ∧
        ∀ R' ∈ Ioo (R - εInner) (R + εOuter), ∀ (p : sphere (0 : F) 1) (q : sphere (0 : H) 1),
          D (e.symm (quadraticMorseCollarPath R' p q (a - c))) =
            e.symm (quadraticMorseCollarPath R' p q (b - c)) := by
  obtain ⟨ρ, hρ, hExact, hInside⟩ := exists_smoothMorseRadiusCutoff e he hr hMax hChart
  let K := (f ⁻¹' Icc l u) ∩ {x | R - εInner ≤ ρ x}
  let A := K ∩ {x | ρ x ≤ R + εOuter}
  let U := e.source ∩ e ⁻¹' quadraticMorseNonzeroDirections F H
  have hLo : 0 < R - εInner := (abs_nonneg _).trans_lt (hSafe a (Ioo_subset_Icc_self ha))
  have hR₀ : 0 ≤ Rmax := by linarith
  have hZeroT : (0 : F × H) ∈ e.target := hChart (mem_ball_self hr)
  have hZeroρ : ρ (e.symm 0) = 0 := by
    rw [hExact _ (e.map_target hZeroT)]
    · simp [e.right_inv hZeroT, quadraticMorseSquaredRadius]
    · simpa [e.right_inv hZeroT, quadraticMorseSquaredRadius] using hR₀
  have hK : IsCompact K := hComp.inter_right (isClosed_le continuous_const hρ.continuous)
  have hA : IsClosed A := hK.isClosed.inter (isClosed_le hρ.continuous continuous_const)
  have hAU : A ⊆ U := by
    intro x hx
    obtain ⟨hH, hLoX, hHiX⟩ : f x ∈ Icc l u ∧ R - εInner ≤ ρ x ∧ ρ x ≤ R + εOuter :=
      ⟨hx.1.1, hx.1.2, hx.2⟩
    obtain ⟨hxE, hRho⟩ := hInside x (hHiX.trans_lt hR)
    refine ⟨hxE, mem_nonzeroDirections_of_height_lt_radius (e x) ?_⟩
    have hn : f x - c = quadraticMorseFunction (e x) := by rw [hHeight x hxE]; ring
    rw [← hn, ← hRho]
    exact (hSafe (f x) hH).trans_le hLoX
  obtain ⟨W₀, hW₀, hUnit₀, hRad₀, hLift⟩ := exists_morseChart_tangentHeightLift f hf c e he hei hHeight
  obtain ⟨C, W, hC, hOff, hW, hUnit, hMatch⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf hK hA inter_subset_left
      (e.isOpen_inter_preimage (quadraticMorseNonzeroDirections F H).isOpen) hAU
      (fun x hx => hRegular x hx.1 (ne_of_mem_of_not_mem hx (by
        intro hz
        have h : R - εInner ≤ ρ (e.symm 0) := hz.2
        rw [hZeroρ] at h
        exact hLo.not_ge h)))
      W₀ hW₀ (fun x hx => hUnit₀ x hx.1)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hC hOff
  have hRad (x : M) (hx : f x ∈ Ioo l u) (hRho : ρ x ∈ Ioo (R - εInner) (R + εOuter)) :
      mfderiv (Model E) (Model ℝ) ρ x (W x) = (0 : ℝ) := by
    have hAx : x ∈ A := ⟨⟨Ioo_subset_Icc_self hx, hRho.1.le⟩, hRho.2.le⟩
    have hNear : ∀ᶠ y in 𝓝 x, ρ y < Rmax :=
      hρ.continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (hRho.2.trans hR))
    have hEq : ρ =ᶠ[𝓝 x] quadraticMorseSquaredRadius ∘ e :=
      hNear.mono fun y hy => (hInside y hy).2
    rw [hMatch x hAx, hEq.mfderiv_eq]
    exact hRad₀ x (hAU hAx)
  let D : M ≃ₘ^∞⟮Model E, Model E⟯ M :=
    { toFun := fun x => Φ (x, b - a)
      invFun := fun y => Φ (y, a - b)
      left_inv := fun x => by
        change Φ (Φ (x, b - a), a - b) = x
        rw [← hAdd, show b - a + (a - b) = 0 by ring, hZero]
      right_inv := fun y => by
        change Φ (Φ (y, a - b), b - a) = y
        rw [← hAdd, show a - b + (b - a) = 0 by ring, hZero]
      contMDiff_toFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
      contMDiff_invFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const) }
  let ε := min εInner εOuter
  have hε : 0 < ε := lt_min hεInner hεOuter
  have hSmaller : Ioo (R - ε) (R + ε) ⊆ Ioo (R - εInner) (R + εOuter) :=
    Ioo_subset_Ioo (sub_le_sub_left (min_le_left _ _) _) (by
      have h : ε ≤ εOuter := min_le_right _ _
      linarith)
  refine ⟨ρ, hρ, hExact, hInside, D,
    exteriorLevels_iff_of_heightFlow f ρ hf hρ W Φ hΦ hZero hFlow hAdd ha hb hε
      (fun x hx hxR => hUnit x ⟨Ioo_subset_Icc_self hx, (sub_le_self R hεInner.le).trans hxR⟩)
      (fun x hx hRx => hRad x hx (hSmaller hRx)), ?_⟩
  intro R' hR' p q
  let γ (t : ℝ) := e.symm (quadraticMorseCollarPath R' p q (a - c + t))
  have hγ : IsMIntegralCurveOn (I := Model E) γ W (Ioo (l - a) (u - a)) := by
    apply morseCollarPath_isMIntegralCurveOn e hei W
    intro t ht z
    have hht : a + t ∈ Icc l u := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz := (hSafe (a + t) hht).trans hR'.1
    rw [show a + t - c = a - c + t by ring] at hz
    obtain ⟨_, hZHeight, hZRadius⟩ := quadraticMorseCollarPath_height_radius R' p q hz
    have hTZ : z ∈ e.target := hChart (quadraticMorseClosedRadius_subset_ball hr hMax
      (show quadraticMorseSquaredRadius z ≤ Rmax from hZRadius.trans_le (hR'.2.trans hR).le))
    have hRS : ρ (e.symm z) = R' := by
      rw [hExact _ (e.map_target hTZ), e.right_inv hTZ, hZRadius]
      rw [e.right_inv hTZ, hZRadius]
      exact (hR'.2.trans hR).le
    have hFS : f (e.symm z) = a + t := by
      rw [hHeight _ (e.map_target hTZ), e.right_inv hTZ, hZHeight]
      ring
    have hAX : e.symm z ∈ A := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change f (e.symm z) ∈ Icc l u
        rwa [hFS]
      · change R - εInner ≤ ρ (e.symm z)
        rw [hRS]
        exact hR'.1.le
      · change ρ (e.symm z) ≤ R + εOuter
        rw [hRS]
        exact hR'.2.le
    refine ⟨hz, hTZ, ?_⟩
    rw [hMatch _ hAX, hLift _ (hAU hAX), e.right_inv hTZ]
  have h₀ : (0 : ℝ) ∈ Ioo (l - a) (u - a) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hEnd : b - a ∈ Ioo (l - a) (u - a) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h₀
    (hW.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    ((hFlow (γ 0)).isMIntegralCurveOn _) hγ (hZero (γ 0)) hEnd
  change Φ (γ 0, b - a) = γ (b - a) at hEq
  change Φ (e.symm (quadraticMorseCollarPath R' p q (a - c)), b - a) = _
  simpa only [γ, add_zero, show a - c + (b - a) = b - c by ring] using hEq


/-- The Morse exterior transition with equal collar widths on both sides. -/
theorem exists_morseCollar_ambientDiffeomorph (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f) {c : ℝ}
    (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model E) (Model (F × H)) ∞ e e.source)
    (hei : ContMDiffOn (Model (F × H)) (Model E) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u a b r R ε Rmax : ℝ}
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hr : 0 < r) (hε : 0 < ε)
    (hR : R + ε < Rmax) (hMax : Rmax < r ^ 2)
    (hChart : ball (0 : F × H) r ⊆ e.target)
    (hSafe : ∀ h ∈ Icc l u, |h - c| < R - ε)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model E) (Model ℝ) f x ≠ 0) :
    ∃ ρ : M → ℝ, ContMDiff (Model E) (Model ℝ) ∞ ρ ∧
      (∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ Rmax →
        ρ x = quadraticMorseSquaredRadius (e x)) ∧
      (∀ x, ρ x < Rmax → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x)) ∧
      ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M,
        (∀ x, f x = a ∧ R < ρ x ↔ f (D x) = b ∧ R < ρ (D x)) ∧
        ∀ R' ∈ Ioo (R - ε) (R + ε), ∀ (p : sphere (0 : F) 1) (q : sphere (0 : H) 1),
          D (e.symm (quadraticMorseCollarPath R' p q (a - c))) =
            e.symm (quadraticMorseCollarPath R' p q (b - c)) := by
  exact exists_morseCollar_ambientDiffeomorph_asymmetric f hf e he hei hHeight ha hb hr hε hε hR hMax
    hChart hSafe hComp hRegular

end

end Uniruledness.AbelianCover
