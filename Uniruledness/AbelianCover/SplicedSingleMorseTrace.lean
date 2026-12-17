import Uniruledness.AbelianCover.SplicedCompactMorseBand
import Uniruledness.AbelianCover.MorseHeightTranslation

/-! Insert a singly critical Morse trace at a prescribed regular level. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M N : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]

set_option maxHeartbeats 23500000 in
/-- Translate the incoming height of the new trace to the marked height
of the retained band, then splice inside a common regular collar. The
original lower level and the marked outgoing level survive exactly. -/
theorem exists_spliced_singleMorseTrace
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {t₀ a δ b t₁ lo hi : ℝ} (hδ : 0 < δ) (hStep : t₀ ≤ a - δ)
    (hK : IsCompact (f ⁻¹' Icc t₀ (a + δ)))
    (hRf : ∀ x, f x ∈ Icc (a - δ) (a + δ) → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hR₀ : ∀ x, f x = t₀ → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (p : N) (hb : lo < b) (hp₀ : b < g p) (hp₁ : g p < t₁) (ht₁ : t₁ < hi)
    (hCrit : ∀ y, mfderiv (J (I → ℝ)) R g y = 0 ↔ y = p)
    (hCompact : ∀ l u, lo < l → u < hi → IsCompact (g ⁻¹' Icc l u))
    {d : ℕ} (hDim : Fintype.card I = d + 1)
    (hDf : InjOn f {x | f x ∈ Icc t₀ a ∧ mfderiv (J (I → ℝ)) R f x = 0})
    (hMf : ∀ x, f x ∈ Icc t₀ a → mfderiv (J (I → ℝ)) R f x = 0 → HasPSCMorseChart (I := I) f x d)
    (hMg : HasPSCMorseChart (I := I) g p d)
    (A₀ : RegularLevelAtlas (I := I) f t₀ d) (A : RegularLevelAtlas (I := I) f a d)
    (B : RegularLevelAtlas (I := I) g b d) (B₁ : RegularLevelAtlas (I := I) g t₁ d)
    (x₀ : {x // f x = a}) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∀ D : {x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {x // g x = b},
      let c := a - b
      let g' : N → ℝ := fun y => c + g y
      let hg' : ContMDiff (J (I → ℝ)) R ∞ g' := contMDiff_const.add hg
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ a + ε < c + g p ∧
        let U := heightBandLowerOpen f hf.continuous (a + ε)
        let V := heightBandUpperOpen g' hg'.continuous (a - ε)
        ∃ (e : OpenPartialHomeomorph U V)
          (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
          (hei : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target),
          letI := openOverlapChartedSpace (E := I → ℝ) e
          letI := openOverlapGlue_isManifold e he hei
          T2Space (OpenOverlapGlue e) ∧ SigmaCompactSpace (OpenOverlapGlue e) ∧
          e.source = {x | a - ε < f x.val} ∧ e.target = {y | g' y.val < a + ε} ∧
          (∀ x : U, ∀ h : f x.val = a, (e x).val = (D ⟨x.val, h⟩).val) ∧
          ∃ F : OpenOverlapGlue e → ℝ,
            ContMDiff (J (I → ℝ)) R ∞ F ∧
            (∀ x, F (openOverlapGlueInl e x) = f x.val) ∧ (∀ y, F (openOverlapGlueInr e y) = g' y.val) ∧
            IsCompact (F ⁻¹' Icc t₀ (c + t₁)) ∧
            {z | mfderiv (J (I → ℝ)) R F z = 0} =
              openOverlapGlueInl e '' {x | mfderiv (J (I → ℝ)) R f x.val = 0} ∪
              openOverlapGlueInr e '' {y | y.val = p} ∧
            InjOn F {z | F z ∈ Icc t₀ (c + t₁) ∧ mfderiv (J (I → ℝ)) R F z = 0} ∧
            (∀ z, F z ∈ Icc t₀ (c + t₁) → mfderiv (J (I → ℝ)) R F z = 0 → HasPSCMorseChart (I := I) F z d) ∧
            ∃ (C₀ : RegularLevelAtlas (I := I) F t₀ d) (C₁ : RegularLevelAtlas (I := I) F (c + t₁) d),
              letI := A₀.chartedSpace
              letI := B₁.chartedSpace
              letI := C₀.chartedSpace
              letI := C₁.chartedSpace
              ∃ (D₀ : {x // f x = t₀} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t₀})
                (D₁ : {y // g y = t₁} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = c + t₁}),
                (∀ x, ∃ x' : U, x'.val = x.val ∧ (D₀ x).val = openOverlapGlueInl e x') ∧
                ∀ y, ∃ y' : V, y'.val = y.val ∧ (D₁ y).val = openOverlapGlueInr e y' := by
  let := A.chartedSpace
  let := B.chartedSpace
  intro D c g' hg'
  obtain ⟨_, hDer, hBand, hChart⟩ := heightTranslation_data hg c
  let ε := min δ (min ((b - lo) / 2) ((g p - b) / 2))
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith) (by linarith))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεL : ε ≤ (b - lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεR : ε ≤ (g p - b) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hL : lo < a - ε - c := by dsimp [c]; linarith
  have hR : a + ε < c + g p := by dsimp [c]; linarith
  have ht₀' : t₀ ≤ a - ε := hStep.trans (by linarith)
  have ha : a ∈ Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  have ht₁' : a + ε ≤ c + t₁ := hR.le.trans (by linarith)
  have hK' : IsCompact (f ⁻¹' Icc (a - ε) (a + ε)) :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc ht₀' (by linarith)))
  have hK₀ : IsCompact (f ⁻¹' Icc t₀ a) :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc le_rfl (by linarith)))
  have hL' : IsCompact (g' ⁻¹' Icc (a - ε) (a + ε)) := by
    rw [hBand]
    exact hCompact _ _ hL (by linarith)
  have hL₁ : IsCompact (g' ⁻¹' Icc a (c + t₁)) := by
    rw [hBand, add_sub_cancel_left]
    exact hCompact _ _ (by dsimp [c]; linarith) ht₁
  have hRf' (x : M) (hx : f x ∈ Icc (a - ε) (a + ε)) : mfderiv (J (I → ℝ)) R f x ≠ 0 :=
    hRf x (Icc_subset_Icc (by linarith) (by linarith) hx)
  have hCrit' (y : N) : mfderiv (J (I → ℝ)) R g' y = 0 ↔ y = p := (congrArg (· = 0) (hDer y)).to_iff.trans (hCrit y)
  have hRg' (y : N) (hy : g' y ∈ Icc (a - ε) (a + ε)) : mfderiv (J (I → ℝ)) R g' y ≠ 0 :=
    fun h => hR.not_ge ((hCrit' y).mp h ▸ hy.2)
  have hB (y : N) (hy : g y = b) : mfderiv (J (I → ℝ)) R g y ≠ 0 :=
    fun h => hp₀.ne (hy.symm.trans (congrArg g ((hCrit y).mp h)))
  have hB₁ (y : N) (hy : g y = t₁) : mfderiv (J (I → ℝ)) R g y ≠ 0 :=
    fun h => hp₁.ne ((congrArg g ((hCrit y).mp h)).symm.trans hy)
  have hR₁ (y : N) (hy : g' y = c + t₁) : mfderiv (J (I → ℝ)) R g' y ≠ 0 := by
    rw [hDer]
    exact hB₁ y (add_left_cancel hy)
  obtain ⟨B', J₀, hJ₀⟩ := exists_regularLevel_heightTranslation hg c (s := a) (sub_add_cancel a b) B hDim hB
  obtain ⟨B₁', J₁, hJ₁⟩ := exists_regularLevel_heightTranslation hg c rfl B₁ hDim hB₁
  let := B'.chartedSpace
  let := B₁.chartedSpace
  let := B₁'.chartedSpace
  have hDg : InjOn g' {y | g' y ∈ Icc a (c + t₁) ∧ mfderiv (J (I → ℝ)) R g' y = 0} :=
    fun _ hy _ hz _ => ((hCrit' _).mp hy.2).trans ((hCrit' _).mp hz.2).symm
  have hMg' (y : N) (_ : g' y ∈ Icc a (c + t₁)) (hy : mfderiv (J (I → ℝ)) R g' y = 0) :
      HasPSCMorseChart (I := I) g' y d := ((hCrit' y).mp hy).symm ▸ hChart p d hMg
  obtain ⟨e, he, hei, hHaus, hSigma, hES, hET, hD, F, hF, hLeft, hRight, hBandF, hCritF, hDist, hMorse,
    C₀, C₁, D₀, D₁, hD₀, hD₁⟩ :=
    exists_spliced_compactMorseBand f g' hf hg' ht₀' ha ht₁' hDim A B' A₀ B₁'
      hK' hL' hK₀ hL₁ hRf' hRg' hR₀ hR₁ hDf hDg hMf hMg' x₀ (D.trans J₀)
  let := openOverlapChartedSpace (E := I → ℝ) e
  let := openOverlapGlue_isManifold e he hei
  let := A₀.chartedSpace
  let := C₀.chartedSpace
  let := C₁.chartedSpace
  have hCritV : {y : heightBandUpperOpen g' hg'.continuous (a - ε) |
      mfderiv (J (I → ℝ)) R g' y.val = 0} = {y | y.val = p} :=
    Set.ext (fun y => hCrit' y.val)
  refine ⟨ε, hε, hεδ, hR, e, he, hei, hHaus, hSigma, hES, hET, fun x h => (hD x h).trans (hJ₀ (D ⟨x.val, h⟩)),
    F, hF, hLeft, hRight, hBandF, hCritF.trans ?_, hDist, hMorse, C₀, C₁, D₀, J₁.trans D₁, ?_, ?_⟩
  · rw [hCritV]
  · intro x
    exact ⟨_, rfl, hD₀ x⟩
  · intro y
    exact ⟨_, hJ₁ y, hD₁ (J₁ y)⟩

end

end Uniruledness.AbelianCover
