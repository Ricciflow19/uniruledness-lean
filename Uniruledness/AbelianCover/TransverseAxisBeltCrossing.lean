import Uniruledness.AbelianCover.SmoothCircleRealParameter
import Uniruledness.AbelianCover.FiniteTransverseIntersections
import Uniruledness.AbelianCover.SmoothOpenSubsetTransition

/-! A straight circle germ crosses the zero slice of a product belt
chart transversely. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] := 𝓘(ℝ, A)
private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Sph (V : Type) [NormedAddCommGroup V] := sphere (0 : V) 1

local instance transverseCircleDim : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem surjective_fderiv_axis_difference
    (hD : finrank ℝ D = 1) (L : (D × E) ≃L[ℝ] F) (K : Euc 1 ≃L[ℝ] ℝ)
    {v : D} (hv : v ≠ 0) (w : E) (t₀ : ℝ) (θ : ℝ → ℝ)
    (hθ : DifferentiableAt ℝ θ t₀) (hSpeed : deriv θ t₀ ≠ 0) :
    Surjective (fderiv ℝ (fun z : Euc 1 × E => L (θ (K z.1) • v, w - z.2)) (K.symm t₀, w)) := by
  let z₀ := (K.symm t₀, w)
  let a : (Euc 1 × E) →L[ℝ] ℝ :=
    (K : Euc 1 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Euc 1) E)
  have ha : a z₀ = t₀ := K.apply_symm_apply t₀
  have hθ' : HasDerivAt θ (deriv θ t₀) (a z₀) := ha.symm ▸ hθ.hasDerivAt
  have h₁ := (hθ'.hasFDerivAt.comp z₀ a.hasFDerivAt).smul_const v
  have h₂ := (hasFDerivAt_const w z₀).sub (ContinuousLinearMap.snd ℝ (Euc 1) E).hasFDerivAt
  have hF := L.hasFDerivAt.comp z₀ (h₁.prodMk h₂)
  have hFderiv : fderiv ℝ (fun z : Euc 1 × E => L (θ (K z.1) • v, w - z.2)) z₀ = _ := hF.fderiv
  change Surjective (fderiv ℝ _ z₀)
  rw [hFderiv]
  intro y
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hD hv (L.symm y).1
  refine ⟨(K.symm (c / deriv θ t₀), -(L.symm y).2), ?_⟩
  change L ((K (K.symm (c / deriv θ t₀)) * deriv θ t₀) • v, 0 - -(L.symm y).2) = y
  rw [K.apply_symm_apply, div_mul_cancel₀ _ hSpeed, hc, zero_sub, neg_neg,
    Prod.mk.eta, L.apply_symm_apply]

variable {V X : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r : ℕ} [Fact (finrank ℝ V = r + 1)]
  [TopologicalSpace X] [ChartedSpace F X]

set_option maxHeartbeats 7500000 in
/-- The explicit product chart makes the belt and the circle transverse
at the crossing of the zero slice and the straight axis. -/
theorem transverse_axis_belt_crossing
    (H : OpenPartialHomeomorph (D × Sph V) X)
    (hH : ContMDiffOn ((J D).prod (𝓡 r)) (J F) ∞ H H.source)
    (hHi : ContMDiffOn (J F) ((J D).prod (𝓡 r)) ∞ H.symm H.target)
    (L : (D × Euc r) ≃L[ℝ] F) (hD : finrank ℝ D = 1)
    (v : D) (hv : v ≠ 0) (w : Sph V) (hSource : (0, w) ∈ H.source)
    (j : Circle → X) (t₀ : ℝ) (θ : ℝ → ℝ) (h0 : θ t₀ = 0)
    (hθ : ContDiff ℝ ∞ θ) (hSpeed : 0 < deriv θ t₀)
    (hLocal : (fun t => j (Circle.exp (2 * Real.pi * t))) =ᶠ[𝓝 t₀]
      (fun t => H (θ t • v, w))) :
    IsTransverseIntersectionAt (D := Euc 1) (D' := Euc r) (F := F)
      j (fun z : Sph V => H (0, z)) (Circle.exp (2 * Real.pi * t₀)) w := by
  let exp' (t : ℝ) := Circle.exp (2 * Real.pi * t)
  let z₀ := exp' t₀
  have hj₀ : j z₀ = H (0, w) := by simpa only [h0, zero_smul] using hLocal.eq_of_nhds
  let s := chartAt (Euc r) w
  have hwS : w ∈ s.source := mem_chart_source _ _
  have hZ : H (0, w) ∈ H.target := H.map_source hSource
  have hLoc : IsLocalDiffeomorphOn (J ℝ) (𝓡 1) ∞ exp' ({t₀} : Set ℝ) := by
    rintro ⟨t, ht⟩
    change t = t₀ at ht
    subst t
    exact isLocalDiffeomorphAt_circle_period_one t₀
  obtain ⟨U, hUS, _, _, hU, hUs, hUi⟩ :=
    exists_openPartialHomeomorph_near_compact (J ℝ) (𝓡 1) exp' (isCompact_singleton (x := t₀))
      isOpen_univ (subset_univ _) (fun _ hx _ hy _ => hx.trans hy.symm) hLoc
  have htU : t₀ ∈ U.source := hUS (mem_singleton t₀)
  have hzU : z₀ ∈ U.target := by
    change exp' t₀ ∈ U.target
    rw [← congrFun hU t₀]
    exact U.map_source htU
  let K : ℝ ≃L[ℝ] Euc 1 := (LinearEquiv.ofFinrankEq (R := ℝ) ℝ (Euc 1)
    (by rw [finrank_self, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
  let k := K.toHomeomorph.toOpenPartialHomeomorph
  let jChart := U.symm.trans k
  let a := (OpenPartialHomeomorph.refl D).prod s
  let b := L.toHomeomorph.toOpenPartialHomeomorph
  let c := (H.symm.trans a).trans b
  have hjC : z₀ ∈ jChart.source := ⟨hzU, mem_univ _⟩
  have hHC : H (0, w) ∈ c.source := by
    refine ⟨⟨hZ, ?_⟩, mem_univ _⟩
    change H.symm (H (0, w)) ∈ a.source
    rw [H.left_inv hSource]
    exact ⟨mem_univ _, hwS⟩
  have hiJ : ContMDiffOn (J (Euc 1)) (𝓡 1) ∞ jChart.symm jChart.target := by
    exact hUs.comp K.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)
  have hs : ContMDiffOn (𝓡 r) (J (Euc r)) ∞ s s.source := contMDiffOn_chart
  have hsi : ContMDiffOn (J (Euc r)) (𝓡 r) ∞ s.symm s.target := contMDiffOn_chart_symm
  have ha : ContMDiffOn ((J D).prod (𝓡 r)) (J (D × Euc r)) ∞ a a.source :=
    contMDiffOn_fst.prodMk_space (hs.comp contMDiffOn_snd (fun _ hx => hx.2))
  have hai : ContMDiffOn (J (D × Euc r)) ((J D).prod (𝓡 r)) ∞ a.symm a.target :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hsi.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2))
  have hHa : ContMDiffOn (J F) (J (D × Euc r)) ∞ (H.symm.trans a) (H.symm.trans a).source :=
    ha.comp (hHi.mono inter_subset_left) (fun _ hx => hx.2)
  have hb : ContMDiffOn (J F) (J (D × Euc r)) ∞ b.symm c.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have hc : ContMDiffOn (J F) (J F) ∞ c c.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (hHa.mono inter_subset_left)
  have hHai : ContMDiffOn (J (D × Euc r)) (J F) ∞ (H.symm.trans a).symm (H.symm.trans a).target :=
    hH.comp (hai.mono inter_subset_left) (fun _ hx => hx.2)
  have hci : ContMDiffOn (J F) (J F) ∞ c.symm c.target :=
    hHai.comp hb (fun _ hx => hx.2)
  refine ⟨jChart, s, c, hjC, hwS, hj₀.symm ▸ hHC, hHC, hiJ, hsi, hc, hci, ?_⟩
  have hCenter : jChart z₀ = K t₀ := by
    change K (U.symm (exp' t₀)) = K t₀
    rw [← congrFun hU t₀, U.left_inv htU]
  rw [hCenter]
  let base := (K t₀, s w)
  have hTime : ContinuousAt (fun z : Euc 1 × Euc r => K.symm z.1) base :=
    K.symm.continuous.continuousAt.comp continuousAt_fst
  have hTime₀ : K.symm base.1 = t₀ := K.symm_apply_apply t₀
  have hTimeEq : ∀ᶠ z in 𝓝 base, j (exp' (K.symm z.1)) = H (θ (K.symm z.1) • v, w) := by
    have hNear : (fun t => j (exp' t)) =ᶠ[𝓝 (K.symm base.1)] (fun t => H (θ t • v, w)) := by
      rwa [hTime₀]
    exact hTime.eventually hNear
  have hAxisC : ContinuousAt (fun z : Euc 1 × Euc r => (θ (K.symm z.1) • v, w)) base :=
    ((hθ.continuous.continuousAt.comp hTime).smul continuousAt_const).prodMk continuousAt_const
  have hAxis₀ : (θ (K.symm base.1) • v, w) = (0, w) := by rw [hTime₀, h0, zero_smul]
  have hAxisH : ∀ᶠ z in 𝓝 base, (θ (K.symm z.1) • v, w) ∈ H.source := by
    apply hAxisC.eventually
    change H.source ∈ 𝓝 (θ (K.symm base.1) • v, w)
    rw [hAxis₀]
    exact H.open_source.mem_nhds hSource
  have hst : s w ∈ s.target := s.map_source hwS
  have hsInv : ContinuousAt (fun z : Euc 1 × Euc r => s.symm z.2) base :=
    (s.symm.continuousAt (show base.2 ∈ s.target from hst)).comp
      (show ContinuousAt (Prod.snd : Euc 1 × Euc r → Euc r) base from continuousAt_snd)
  have hBeltH : ∀ᶠ z in 𝓝 base, ((0 : D), s.symm z.2) ∈ H.source := by
    have hC : ContinuousAt (fun z : Euc 1 × Euc r => ((0 : D), s.symm z.2)) base :=
      continuousAt_const.prodMk hsInv
    apply hC.eventually
    change H.source ∈ 𝓝 (0, s.symm (s w))
    rw [s.left_inv hwS]
    exact H.open_source.mem_nhds hSource
  have hsT : ∀ᶠ z in 𝓝 base, z.2 ∈ s.target :=
    continuousAt_snd.eventually (s.open_target.eventually_mem hst)
  have hEq : intersectionEquationInCharts j (fun z : Sph V => H (0, z)) jChart s c
      =ᶠ[𝓝 base] (fun z : Euc 1 × Euc r => L (θ (K.symm z.1) • v, s w - z.2)) := by
    filter_upwards [hTimeEq, hAxisH, hBeltH, hsT] with z hEq hA hB hsT'
    change L ((a (H.symm (j (U (K.symm z.1)))))) - L (a (H.symm (H (0, s.symm z.2)))) = _
    rw [congrFun hU, hEq, H.left_inv hA, H.left_inv hB, ← map_sub]
    congr 1
    exact Prod.ext (by simp [a]) (by change s w - s (s.symm z.2) = _; rw [s.right_inv hsT'])
  change Surjective (fderiv ℝ _ base)
  rw [hEq.fderiv_eq]
  simpa only [ContinuousLinearEquiv.symm_symm] using
    surjective_fderiv_axis_difference hD L K.symm hv (s w) t₀ θ
      ((hθ.differentiable (by simp)) t₀) hSpeed.ne'

end

end Uniruledness.AbelianCover
