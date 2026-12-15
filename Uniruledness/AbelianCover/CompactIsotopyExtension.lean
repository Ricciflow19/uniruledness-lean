import Uniruledness.AbelianCover.TimePreservingChartLift
import Uniruledness.AbelianCover.RegularBandFlow

/-! Extend a time-preserving local isotopy on a compact subset by a global height flow. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

local instance timeProductChartedSpace {G Q : Type*} [TopologicalSpace G] [TopologicalSpace Q]
    [ChartedSpace G Q] : ChartedSpace (ℝ × G) (ℝ × Q) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ G) (ℝ × Q))

set_option backward.isDefEq.respectTransparency false in
private theorem timePath_hasMFDerivAt (p : P) (t : ℝ) :
    HasMFDerivAt (Model ℝ) (Model (ℝ × F)) (fun s => (s, p)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : ℝ × F)) := by
  rw [show Model (ℝ × F) = (Model ℝ).prod (Model F) from modelWithCornersSelf_prod]
  have hId : HasMFDerivAt (Model ℝ) (Model ℝ) (id : ℝ → ℝ) t (1 : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_id t
  have hConst : HasMFDerivAt (Model ℝ) (Model F) (fun _ : ℝ => p) t 0 :=
    hasMFDerivAt_const p t
  apply (hId.prodMk hConst).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro v
  change ((v : ℝ), (0 : F)) = ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : ℝ × F)) v
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  have hPair (w : ℝ) : (w, (0 : F)) = w • ((1, 0) : ℝ × F) := by
    apply Prod.ext
    · change w = w * 1
      rw [mul_one]
    · change (0 : F) = w • (0 : F)
      rw [smul_zero]
  exact hPair v

set_option maxHeartbeats 7200000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A smooth local isotopy of a compact subset, whose graph is a smooth
time-preserving partial diffeomorphism, is realized there by a smooth
ambient diffeomorphism between times zero and one. -/
theorem exists_compactIsotopyExtension
    (T : OpenPartialHomeomorph (ℝ × P) (ℝ × M))
    (hT : ContMDiffOn (Model (ℝ × F)) (Model (ℝ × E)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (ℝ × E)) (Model (ℝ × F)) ∞ T.symm T.target)
    (hTime : ∀ z ∈ T.source, (T z).1 = z.1)
    {K : Set P} (hK : IsCompact K) {l u : ℝ}
    (h₀ : (0 : ℝ) ∈ Ioo l u) (h₁ : (1 : ℝ) ∈ Ioo l u)
    (hDomain : Icc l u ×ˢ K ⊆ T.source) :
    ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M, ∀ p ∈ K, D (T (0, p)).2 = (T (1, p)).2 := by
  let : IsManifold (Model (ℝ × E)) ∞ (ℝ × M) := by
    rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ M
  let s (z : ℝ × M) := z.1
  let C : Set (ℝ × M) := Icc l u ×ˢ univ
  let A := T '' (Icc l u ×ˢ K)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hA : IsCompact A := (isCompact_Icc.prod hK).image_of_continuousOn (T.continuousOn.mono hDomain)
  have hAC : A ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hTime z (hDomain hz)).symm ▸ hz.1, mem_univ _⟩
  have hAT : A ⊆ T.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.map_source (hDomain hz)
  have hs : ContMDiff (Model (ℝ × E)) (Model ℝ) ∞ s := by
    rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hReg (z : ℝ × M) : mfderiv (Model (ℝ × E)) (Model ℝ) s z ≠ 0 := by
    intro h
    have hm := congrArg (fun D : (ℝ × E) →L[ℝ] ℝ => D (1, 0)) h
    change mfderiv (Model (ℝ × E)) (Model ℝ) Prod.fst z (1, 0) = (0 : ℝ) at hm
    have hF : (mfderiv (Model (ℝ × E)) (Model ℝ) Prod.fst z : (ℝ × E) →L[ℝ] ℝ) =
        ContinuousLinearMap.fst ℝ ℝ E := by
      rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
      exact mfderiv_fst
    have hm' := (congrArg (fun A : (ℝ × E) →L[ℝ] ℝ => A (1, 0)) hF).symm.trans hm
    exact (one_ne_zero : (1 : ℝ) ≠ 0) hm' 
  have hLift := exists_timePreservingChartLift T
    (by simpa only [modelWithCornersSelf_prod] using hT)
    (by simpa only [modelWithCornersSelf_prod] using hTi) hTime
  simp only [← modelWithCornersSelf_prod] at hLift
  obtain ⟨W₀, hW₀, hUnit₀, hTangent₀⟩ := hLift
  obtain ⟨C₀, W, hC₀, hOff, hSmooth, hUnit, hMatch⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching s hs hC hA.isClosed hAC
      T.open_target hAT (fun z _ => hReg z) W₀ hW₀ (fun z hz => hUnit₀ z hz.1)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hSmooth hC₀ hOff
  have hUnit' (z : ℝ × M) (hz : s z ∈ Ioo l u) :
      mfderiv (Model (ℝ × E)) (Model ℝ) s z (W z) = (1 : ℝ) :=
    hUnit z ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
  let H := regularBandLevelHomeomorph s hs W Φ hΦ hZero hFlow hAdd h₀ h₁ hUnit'
  have hFwd (x : M) : (Φ ((0, x), 1)).1 = 1 := by
    have h := (H ⟨(0, x), rfl⟩).2
    change (Φ ((0, x), 1 - 0)).1 = 1 at h
    simpa only [sub_zero] using h
  have hBack (y : M) : (Φ ((1, y), -1)).1 = 0 := by
    have h := (H.symm ⟨(1, y), rfl⟩).2
    change (Φ ((1, y), 0 - 1)).1 = 0 at h
    simpa only [zero_sub] using h
  have hPairF (x : M) : ((1 : ℝ), (Φ ((0, x), 1)).2) = Φ ((0, x), 1) :=
    Prod.ext (hFwd x).symm rfl
  have hPairB (y : M) : ((0 : ℝ), (Φ ((1, y), -1)).2) = Φ ((1, y), -1) :=
    Prod.ext (hBack y).symm rfl
  have hSnd : ContMDiff (Model (ℝ × E)) (Model E) ∞ (Prod.snd : ℝ × M → M) := by
    rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hAt (t : ℝ) : ContMDiff (Model E) (Model (ℝ × E)) ∞ (fun x : M => (t, x)) := by
    rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  let D : M ≃ₘ^∞⟮Model E, Model E⟯ M :=
    { toFun := fun x => (Φ ((0, x), 1)).2
      invFun := fun y => (Φ ((1, y), -1)).2
      left_inv := fun x => by
        change (Φ ((1, (Φ ((0, x), 1)).2), -1)).2 = x
        rw [hPairF, ← hAdd, add_neg_cancel, hZero]
      right_inv := fun y => by
        change (Φ ((0, (Φ ((1, y), -1)).2), 1)).2 = y
        rw [hPairB, ← hAdd, neg_add_cancel, hZero]
      contMDiff_toFun := hSnd.comp (hΦ.comp ((hAt 0).prodMk contMDiff_const))
      contMDiff_invFun := hSnd.comp (hΦ.comp ((hAt 1).prodMk contMDiff_const)) }
  refine ⟨D, ?_⟩
  intro p hp
  let γ (t : ℝ) := T (t, p)
  have hIn (t : ℝ) (ht : t ∈ Ioo l u) : (t, p) ∈ T.source := hDomain ⟨Ioo_subset_Icc_self ht, hp⟩
  have hγ : IsMIntegralCurveOn (I := Model (ℝ × E)) γ W (Ioo l u) := by
    intro t ht
    have hA₀ : γ t ∈ A := ⟨(t, p), ⟨Ioo_subset_Icc_self ht, hp⟩, rfl⟩
    have hEval : W (γ t) = mfderiv (Model (ℝ × F)) (Model (ℝ × E)) T (t, p) (1, 0) :=
      (hMatch (γ t) hA₀).trans (hTangent₀ (t, p) (hIn t ht))
    have hDer := HasMFDerivAt.comp t
      ((hT.contMDiffAt (T.open_source.mem_nhds (hIn t ht))).mdifferentiableAt (by simp)).hasMFDerivAt
      (timePath_hasMFDerivAt p t)
    apply (hDer.congr_mfderiv ?_).hasMFDerivWithinAt
    let L : (ℝ × F) →L[ℝ] (ℝ × E) :=
      mfderiv (Model (ℝ × F)) (Model (ℝ × E)) T (t, p)
    change L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : ℝ × F)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t))
    apply ContinuousLinearMap.ext
    intro v
    change L (((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : ℝ × F)) v) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t))) v
    have hL : W (γ t) = L (1, 0) := hEval
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, map_smul, hL]
    rfl
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h₀
    (hSmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    ((hFlow (γ 0)).isMIntegralCurveOn _) hγ (hZero (γ 0)) h₁
  have hStart : γ 0 = (0, (T (0, p)).2) := Prod.ext (hTime (0, p) (hIn 0 h₀)) rfl
  change Φ (γ 0, 1) = γ 1 at hEq
  rw [hStart] at hEq
  exact congrArg Prod.snd hEq

end

end Uniruledness.AbelianCover
