import Uniruledness.AbelianCover.GluedHeightOuterLevels
import Uniruledness.AbelianCover.QuadraticMorseChartOpenPiece
import Uniruledness.AbelianCover.OpenOverlapSigmaCompact

/-! Joining two compact Morse bands along a marked regular level
preserves their outer levels and all their quadratic critical charts. -/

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

set_option maxHeartbeats 17500000 in
/-- Given a smooth matching at an interior regular height, retain the lower
and upper critical crossings with their original local quadratic models. -/
theorem exists_spliced_compactMorseBand
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {t₀ l a u t₁ : ℝ} (ht₀ : t₀ ≤ l) (ha : a ∈ Ioo l u) (ht₁ : u ≤ t₁)
    {d : ℕ} (hDim : Fintype.card I = d + 1)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g a d)
    (A₀ : RegularLevelAtlas (I := I) f t₀ d) (A₁ : RegularLevelAtlas (I := I) g t₁ d)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (g ⁻¹' Icc l u))
    (hK₀ : IsCompact (f ⁻¹' Icc t₀ a)) (hL₁ : IsCompact (g ⁻¹' Icc a t₁))
    (hRf : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hRg : ∀ y, g y ∈ Icc l u → mfderiv (J (I → ℝ)) R g y ≠ 0)
    (hR₀ : ∀ x, f x = t₀ → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hR₁ : ∀ y, g y = t₁ → mfderiv (J (I → ℝ)) R g y ≠ 0)
    (hDf : InjOn f {x | f x ∈ Icc t₀ a ∧ mfderiv (J (I → ℝ)) R f x = 0})
    (hDg : InjOn g {y | g y ∈ Icc a t₁ ∧ mfderiv (J (I → ℝ)) R g y = 0})
    (hMf : ∀ x, f x ∈ Icc t₀ a → mfderiv (J (I → ℝ)) R f x = 0 → HasPSCMorseChart (I := I) f x d)
    (hMg : ∀ y, g y ∈ Icc a t₁ → mfderiv (J (I → ℝ)) R g y = 0 → HasPSCMorseChart (I := I) g y d)
    (x₀ : {x // f x = a}) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    let U := heightBandLowerOpen f hf.continuous u
    let V := heightBandUpperOpen g hg.continuous l
    ∀ D : {x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {y // g y = a},
      ∃ (e : OpenPartialHomeomorph U V)
        (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
        (hei : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := I → ℝ) e
        letI := openOverlapGlue_isManifold e he hei
        T2Space (OpenOverlapGlue e) ∧ SigmaCompactSpace (OpenOverlapGlue e) ∧
        e.source = {x | l < f x.val} ∧ e.target = {y | g y.val < u} ∧
        (∀ x : U, ∀ h : f x.val = a, (e x).val = (D ⟨x.val, h⟩).val) ∧
        ∃ F : OpenOverlapGlue e → ℝ,
          ContMDiff (J (I → ℝ)) R ∞ F ∧
          (∀ x, F (openOverlapGlueInl e x) = f x.val) ∧ (∀ y, F (openOverlapGlueInr e y) = g y.val) ∧
          IsCompact (F ⁻¹' Icc t₀ t₁) ∧
          {z | mfderiv (J (I → ℝ)) R F z = 0} =
            openOverlapGlueInl e '' {x | mfderiv (J (I → ℝ)) R f x.val = 0} ∪
            openOverlapGlueInr e '' {y | mfderiv (J (I → ℝ)) R g y.val = 0} ∧
          InjOn F {z | F z ∈ Icc t₀ t₁ ∧ mfderiv (J (I → ℝ)) R F z = 0} ∧
          (∀ z, F z ∈ Icc t₀ t₁ → mfderiv (J (I → ℝ)) R F z = 0 → HasPSCMorseChart (I := I) F z d) ∧
          ∃ (B₀ : RegularLevelAtlas (I := I) F t₀ d)
            (B₁ : RegularLevelAtlas (I := I) F t₁ d),
            letI := A₀.chartedSpace
            letI := A₁.chartedSpace
            letI := B₀.chartedSpace
            letI := B₁.chartedSpace
            ∃ (D₀ : {x // f x = t₀} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t₀})
              (D₁ : {y // g y = t₁} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t₁}),
              (∀ x, (D₀ x).val = openOverlapGlueInl e
                ⟨x.val, x.property.trans_lt (ht₀.trans_lt (ha.1.trans ha.2))⟩) ∧
              ∀ y, (D₁ y).val = openOverlapGlueInr e
                ⟨y.val, ((ha.1.trans ha.2).trans_le ht₁).trans_eq y.property.symm⟩ := by
  let := A.chartedSpace
  let := B.chartedSpace
  intro U V D
  obtain ⟨e, he, hei, hHaus, hES, hET, hD, F, hF, hLeft, hRight, hCrit, hComp⟩ :=
    exists_gluedHeight_of_markedRegularLevel f g hf hg ha A B hK hL hRf hRg x₀ D
  let := openOverlapChartedSpace (E := I → ℝ) e
  let := openOverlapGlue_isManifold e he hei
  obtain ⟨hi₀, hi₁⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hLt (x : U) (hx : mfderiv (J (I → ℝ)) R f x.val = 0) : f x.val < l := by
    by_contra! h
    exact hRf x.val ⟨h, x.property.le⟩ hx
  have hGt (y : V) (hy : mfderiv (J (I → ℝ)) R g y.val = 0) : u < g y.val := by
    by_contra! h
    exact hRg y.val ⟨y.property.le, h⟩ hy
  have hSplit {z : OpenOverlapGlue e}
      (hz : F z ∈ Icc t₀ t₁ ∧ mfderiv (J (I → ℝ)) R F z = 0) :
      (∃ x : U, x.val ∈ {x | f x ∈ Icc t₀ a ∧ mfderiv (J (I → ℝ)) R f x = 0} ∧
        openOverlapGlueInl e x = z) ∨
      ∃ y : V, y.val ∈ {y | g y ∈ Icc a t₁ ∧ mfderiv (J (I → ℝ)) R g y = 0} ∧
        openOverlapGlueInr e y = z := by
    have hz' : z ∈ {z | mfderiv (J (I → ℝ)) R F z = 0} := hz.2
    rw [hCrit] at hz'
    rcases hz' with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, ⟨⟨(hLeft x) ▸ hz.1.1, ((hLt x hx).trans ha.1).le⟩, hx⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨⟨(ha.2.trans (hGt y hy)).le, (hRight y) ▸ hz.1.2⟩, hy⟩, rfl⟩
  have hCompact : IsCompact (F ⁻¹' Icc t₀ t₁) := by
    apply hComp t₀ t₁
    · rwa [min_eq_right (ha.2.le.trans ht₁)]
    · rwa [max_eq_right (ht₀.trans ha.1.le)]
  let : SigmaCompactSpace U := sigmaCompactSpace_manifold_open (H := I → ℝ) U
  let : SigmaCompactSpace V := sigmaCompactSpace_manifold_open (H := I → ℝ) V
  refine ⟨e, he, hei, hHaus, openOverlapGlue_sigmaCompact e, hES, hET, hD, F, hF, hLeft, hRight,
    hCompact, hCrit, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    rcases hSplit hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases hSplit hw with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
      · rw [hLeft, hLeft] at hzw
        exact congrArg (openOverlapGlueInl e) (Subtype.ext (hDf hx hx' hzw))
      · rw [hLeft, hRight] at hzw
        exact (((hLt x hx.2).trans ((ha.1.trans ha.2).trans (hGt y' hy'.2))).ne hzw).elim
    · rcases hSplit hw with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
      · rw [hRight, hLeft] at hzw
        exact (((hLt x' hx'.2).trans ((ha.1.trans ha.2).trans (hGt y hy.2))).ne hzw.symm).elim
      · rw [hRight, hRight] at hzw
        exact congrArg (openOverlapGlueInr e) (Subtype.ext (hDg hy hy' hzw))
  · intro z hz hZ
    rcases hSplit ⟨hz, hZ⟩ with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact HasPSCMorseChart.of_openPiece U x _ hi₀ (fun x => (hLeft x).trans (zero_add _).symm)
        (hMf x.val hx.1 hx.2)
    · exact HasPSCMorseChart.of_openPiece V y _ hi₁ (fun y => (hRight y).trans (zero_add _).symm)
        (hMg y.val hy.1 hy.2)
  · exact exists_gluedHeight_outer_diffeomorphisms f g hf hg (ha.1.trans ha.2) ht₀ ht₁ hDim
      A₀ A₁ hR₀ hR₁ e he hei F hF hLeft hRight

end

end Uniruledness.AbelianCover
