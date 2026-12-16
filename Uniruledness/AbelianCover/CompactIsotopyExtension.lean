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
ambient diffeomorphism between any two times in the chart's interval. -/
theorem exists_compactIsotopyExtension_between_times
    (T : OpenPartialHomeomorph (ℝ × P) (ℝ × M))
    (hT : ContMDiffOn (Model (ℝ × F)) (Model (ℝ × E)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (ℝ × E)) (Model (ℝ × F)) ∞ T.symm T.target)
    (hTime : ∀ z ∈ T.source, (T z).1 = z.1)
    {K : Set P} (hK : IsCompact K) {l u t₀ t₁ : ℝ}
    (h₀ : t₀ ∈ Ioo l u) (h₁ : t₁ ∈ Ioo l u)
    (hDomain : Icc l u ×ˢ K ⊆ T.source) :
    ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M, ∀ p ∈ K, D (T (t₀, p)).2 = (T (t₁, p)).2 := by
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
  have hFwd (x : M) : (Φ ((t₀, x), t₁ - t₀)).1 = t₁ := (H ⟨(t₀, x), rfl⟩).2
  have hBack (y : M) : (Φ ((t₁, y), t₀ - t₁)).1 = t₀ := (H.symm ⟨(t₁, y), rfl⟩).2
  have hPairF (x : M) : (t₁, (Φ ((t₀, x), t₁ - t₀)).2) = Φ ((t₀, x), t₁ - t₀) :=
    Prod.ext (hFwd x).symm rfl
  have hPairB (y : M) : (t₀, (Φ ((t₁, y), t₀ - t₁)).2) = Φ ((t₁, y), t₀ - t₁) :=
    Prod.ext (hBack y).symm rfl
  have hSnd : ContMDiff (Model (ℝ × E)) (Model E) ∞ (Prod.snd : ℝ × M → M) := by
    rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hAt (t : ℝ) : ContMDiff (Model E) (Model (ℝ × E)) ∞ (fun x : M => (t, x)) := by
    rw [show Model (ℝ × E) = (Model ℝ).prod (Model E) from modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  let D : M ≃ₘ^∞⟮Model E, Model E⟯ M :=
    { toFun := fun x => (Φ ((t₀, x), t₁ - t₀)).2
      invFun := fun y => (Φ ((t₁, y), t₀ - t₁)).2
      left_inv := fun x => by
        change (Φ ((t₁, (Φ ((t₀, x), t₁ - t₀)).2), t₀ - t₁)).2 = x
        rw [hPairF, ← hAdd, show t₁ - t₀ + (t₀ - t₁) = 0 by ring, hZero]
      right_inv := fun y => by
        change (Φ ((t₀, (Φ ((t₁, y), t₀ - t₁)).2), t₁ - t₀)).2 = y
        rw [hPairB, ← hAdd, show t₀ - t₁ + (t₁ - t₀) = 0 by ring, hZero]
      contMDiff_toFun := hSnd.comp (hΦ.comp ((hAt t₀).prodMk contMDiff_const))
      contMDiff_invFun := hSnd.comp (hΦ.comp ((hAt t₁).prodMk contMDiff_const)) }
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
  have hγShift : IsMIntegralCurveOn (I := Model (ℝ × E)) (fun t => γ (t₀ + t)) W
      (Ioo (l - t₀) (u - t₀)) := by
    intro t ht
    have ht' : t₀ + t ∈ Ioo l u := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hF : HasMFDerivAt (Model ℝ) (Model ℝ) (fun y : ℝ => t₀ + y) t (1 : ℝ →L[ℝ] ℝ) := by
      exact ((hasFDerivAt_id (𝕜 := ℝ) t).const_add t₀).hasMFDerivAt
    have hD := ((hγ (t₀ + t) ht').hasMFDerivAt (isOpen_Ioo.mem_nhds ht')).comp t hF
    exact (hD.congr_mfderiv (by ext v; rfl)).hasMFDerivWithinAt
  have hStartTime : (0 : ℝ) ∈ Ioo (l - t₀) (u - t₀) := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have hEndTime : t₁ - t₀ ∈ Ioo (l - t₀) (u - t₀) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hStartTime
    (hSmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    ((hFlow (γ t₀)).isMIntegralCurveOn _) hγShift
    ((hZero (γ t₀)).trans (congrArg γ (add_zero t₀)).symm) hEndTime
  have hStart : γ t₀ = (t₀, (T (t₀, p)).2) := Prod.ext (hTime (t₀, p) (hIn t₀ h₀)) rfl
  change Φ (γ t₀, t₁ - t₀) = γ (t₀ + (t₁ - t₀)) at hEq
  rw [hStart, show t₀ + (t₁ - t₀) = t₁ by ring] at hEq
  exact congrArg Prod.snd hEq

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
    ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M, ∀ p ∈ K, D (T (0, p)).2 = (T (1, p)).2 :=
  exists_compactIsotopyExtension_between_times T hT hTi hTime hK h₀ h₁ hDomain

end

end Uniruledness.AbelianCover
