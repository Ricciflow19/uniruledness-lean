import Uniruledness.AbelianCover.ComplexRoundSphereCharts
import Uniruledness.AbelianCover.FiniteTransverseIntersections
import Uniruledness.AbelianCover.SmoothOpenSubsetTransition
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-! The precise affine cap plane in a marked dual sphere meets the
zero disk coordinate of the belt transversely. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] := 𝓘(ℝ, A)
private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev S₂ := sphere (0 : Euc 3) 1
private abbrev S₄ := sphere (0 : Euc 5) 1

local instance transverseDualCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance transverseDualBeltDimension : Fact (finrank ℝ (Euc 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X]

set_option maxHeartbeats 12000000 in
/-- In the actual cap chart, an affine disk of nonzero scale and
the belt zero slice have complementary transverse directions. -/
theorem transverse_dualSphere_belt_crossing
    (H : OpenPartialHomeomorph (ℂ × S₄) X)
    (hH : ContMDiffOn ((J ℂ).prod (𝓡 4)) (J F) ∞ H H.source)
    (hHi : ContMDiffOn (J F) ((J ℂ).prod (𝓡 4)) ∞ H.symm H.target)
    (L : (ℂ × Euc 4) ≃L[ℝ] F) (w : S₄) (hSource : (0, w) ∈ H.source)
    (j : S₂ → X) (p : S₂) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hLocal : (fun z : ℂ => j (complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
      (z : OnePoint ℂ))) =ᶠ[𝓝 0] (fun z => H (c₀ • z, w))) :
    IsTransverseIntersectionAt (D := Euc 2) (D' := Euc 4) (F := F)
      j (fun z : S₄ => H (0, z))
      (complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p) ((0 : ℂ) : OnePoint ℂ)) w := by
  let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
  let A (z : ℂ) := E (z : OnePoint ℂ)
  let z₀ := A 0
  have hA : IsLocalDiffeomorph (J ℂ) (𝓡 2) ∞ A :=
    complexRoundSphereHomeomorph_affine_localDiffeomorph p (complexSphereHyperplaneCoordinates p)
  have hj₀ : j z₀ = H (0, w) := by simpa only [smul_zero] using hLocal.eq_of_nhds
  let s := chartAt (Euc 4) w
  have hwS : w ∈ s.source := mem_chart_source _ _
  have hZ : H (0, w) ∈ H.target := H.map_source hSource
  obtain ⟨U, hUS, _, _, hU, hUs, hUi⟩ := exists_openPartialHomeomorph_near_compact
    (J ℂ) (𝓡 2) A (isCompact_singleton (x := (0 : ℂ))) isOpen_univ (subset_univ _)
    (fun _ hx _ hy _ => hx.trans hy.symm) (fun z => hA z.val)
  have htU : (0 : ℂ) ∈ U.source := hUS (mem_singleton 0)
  have hzU : z₀ ∈ U.target := by
    change A 0 ∈ U.target
    rw [← congrFun hU 0]
    exact U.map_source htU
  let K : ℂ ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])
  let k := K.toHomeomorph.toOpenPartialHomeomorph
  let jChart := U.symm.trans k
  let a := (OpenPartialHomeomorph.refl ℂ).prod s
  let b := L.toHomeomorph.toOpenPartialHomeomorph
  let c := (H.symm.trans a).trans b
  have hjC : z₀ ∈ jChart.source := ⟨hzU, mem_univ _⟩
  have hHC : H (0, w) ∈ c.source := by
    refine ⟨⟨hZ, ?_⟩, mem_univ _⟩
    change H.symm (H (0, w)) ∈ a.source
    rw [H.left_inv hSource]
    exact ⟨mem_univ _, hwS⟩
  have hiJ : ContMDiffOn (J (Euc 2)) (𝓡 2) ∞ jChart.symm jChart.target :=
    hUs.comp K.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)
  have hs : ContMDiffOn (𝓡 4) (J (Euc 4)) ∞ s s.source := contMDiffOn_chart
  have hsi : ContMDiffOn (J (Euc 4)) (𝓡 4) ∞ s.symm s.target := contMDiffOn_chart_symm
  have ha : ContMDiffOn ((J ℂ).prod (𝓡 4)) (J (ℂ × Euc 4)) ∞ a a.source :=
    contMDiffOn_fst.prodMk_space (hs.comp contMDiffOn_snd (fun _ hx => hx.2))
  have hai : ContMDiffOn (J (ℂ × Euc 4)) ((J ℂ).prod (𝓡 4)) ∞ a.symm a.target :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hsi.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2))
  have hHa : ContMDiffOn (J F) (J (ℂ × Euc 4)) ∞ (H.symm.trans a) (H.symm.trans a).source :=
    ha.comp (hHi.mono inter_subset_left) (fun _ hx => hx.2)
  have hb : ContMDiffOn (J F) (J (ℂ × Euc 4)) ∞ b.symm c.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have hc : ContMDiffOn (J F) (J F) ∞ c c.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (hHa.mono inter_subset_left)
  have hHai : ContMDiffOn (J (ℂ × Euc 4)) (J F) ∞ (H.symm.trans a).symm (H.symm.trans a).target :=
    hH.comp (hai.mono inter_subset_left) (fun _ hx => hx.2)
  have hci : ContMDiffOn (J F) (J F) ∞ c.symm c.target :=
    hHai.comp hb (fun _ hx => hx.2)
  refine ⟨jChart, s, c, hjC, hwS, hj₀.symm ▸ hHC, hHC, hiJ, hsi, hc, hci, ?_⟩
  have hCenter : jChart z₀ = K 0 := by
    change K (U.symm (A 0)) = K 0
    rw [← congrFun hU 0, U.left_inv htU]
  rw [hCenter]
  let base := (K 0, s w)
  have hTime : ContinuousAt (fun z : Euc 2 × Euc 4 => K.symm z.1) base :=
    K.symm.continuous.continuousAt.comp continuousAt_fst
  have hTime₀ : K.symm base.1 = 0 := K.symm_apply_apply 0
  have hTimeEq : ∀ᶠ z in 𝓝 base, j (A (K.symm z.1)) = H (c₀ • K.symm z.1, w) := by
    have hNear : (fun t => j (A t)) =ᶠ[𝓝 (K.symm base.1)] (fun t => H (c₀ • t, w)) := by
      rwa [hTime₀]
    exact hTime.eventually hNear
  have hAxisC : ContinuousAt (fun z : Euc 2 × Euc 4 => (c₀ • K.symm z.1, w)) base :=
    (hTime.const_smul c₀).prodMk continuousAt_const
  have hAxis₀ : (c₀ • K.symm base.1, w) = (0, w) := by rw [hTime₀, smul_zero]
  have hAxisH : ∀ᶠ z in 𝓝 base, (c₀ • K.symm z.1, w) ∈ H.source := by
    apply hAxisC.eventually
    change H.source ∈ 𝓝 (c₀ • K.symm base.1, w)
    rw [hAxis₀]
    exact H.open_source.mem_nhds hSource
  have hst : s w ∈ s.target := s.map_source hwS
  have hsInv : ContinuousAt (fun z : Euc 2 × Euc 4 => s.symm z.2) base :=
    (s.symm.continuousAt (show base.2 ∈ s.target from hst)).comp
      (show ContinuousAt (Prod.snd : Euc 2 × Euc 4 → Euc 4) base from continuousAt_snd)
  have hBeltH : ∀ᶠ z in 𝓝 base, ((0 : ℂ), s.symm z.2) ∈ H.source := by
    have hC : ContinuousAt (fun z : Euc 2 × Euc 4 => ((0 : ℂ), s.symm z.2)) base :=
      continuousAt_const.prodMk hsInv
    apply hC.eventually
    change H.source ∈ 𝓝 (0, s.symm (s w))
    rw [s.left_inv hwS]
    exact H.open_source.mem_nhds hSource
  have hsT : ∀ᶠ z in 𝓝 base, z.2 ∈ s.target :=
    continuousAt_snd.eventually (s.open_target.eventually_mem hst)
  have hEq : intersectionEquationInCharts j (fun z : S₄ => H (0, z)) jChart s c
      =ᶠ[𝓝 base] (fun z : Euc 2 × Euc 4 => L (c₀ • K.symm z.1, s w - z.2)) := by
    filter_upwards [hTimeEq, hAxisH, hBeltH, hsT] with z hEq hA' hB hsT'
    change L (a (H.symm (j (U (K.symm z.1))))) - L (a (H.symm (H (0, s.symm z.2)))) = _
    rw [congrFun hU, hEq, H.left_inv hA', H.left_inv hB, ← map_sub]
    congr 1
    exact Prod.ext (by simp [a]) (by change s w - s (s.symm z.2) = _; rw [s.right_inv hsT'])
  change Surjective (fderiv ℝ _ base)
  rw [hEq.fderiv_eq]
  have hD₁ := (K.symm.hasFDerivAt.comp base
    (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 4)).hasFDerivAt).const_smul c₀
  have hD₂ := (hasFDerivAt_const (s w) base).sub
    (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 4)).hasFDerivAt
  have hD := L.hasFDerivAt.comp base (hD₁.prodMk hD₂)
  have hDerivative : fderiv ℝ (fun z : Euc 2 × Euc 4 => L (c₀ • K.symm z.1, s w - z.2)) base = _ :=
    hD.fderiv
  rw [hDerivative]
  intro y
  refine ⟨(K (c₀⁻¹ • (L.symm y).1), -(L.symm y).2), ?_⟩
  change L (c₀ • K.symm (K (c₀⁻¹ • (L.symm y).1)), 0 - -(L.symm y).2) = y
  rw [K.symm_apply_apply, smul_smul, mul_inv_cancel₀ hc₀, one_smul, zero_sub, neg_neg,
    Prod.mk.eta, L.apply_symm_apply]

end

end Uniruledness.AbelianCover
