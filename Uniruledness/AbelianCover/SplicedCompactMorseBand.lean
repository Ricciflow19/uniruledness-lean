import Uniruledness.AbelianCover.GluedHeightOuterLevels
import Uniruledness.AbelianCover.QuadraticMorseChartOpenPiece

/-! Joining two compact Morse bands along a marked regular level
preserves their outer levels and all their quadratic critical charts. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

/-- Open subsets of a sigma-compact manifold with a locally compact,
second countable model space are sigma compact. -/
theorem sigmaCompactSpace_manifold_open {M H : Type} [TopologicalSpace M] [SigmaCompactSpace M]
    [TopologicalSpace H] [LocallyCompactSpace H] [SecondCountableTopology H] [ChartedSpace H M]
    (U : Opens M) : SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- A gluing covered by two sigma-compact open pieces is sigma compact. -/
theorem openOverlapGlue_sigmaCompact {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    [SigmaCompactSpace L] [SigmaCompactSpace R] (e : OpenPartialHomeomorph L R) :
    SigmaCompactSpace (OpenOverlapGlue e) := by
  let K : ℕ → Set (OpenOverlapGlue e) := fun n =>
    openOverlapGlueInl e '' compactCovering L n ∪ openOverlapGlueInr e '' compactCovering R n
  refine ⟨⟨K, fun n => ?_, ?_⟩⟩
  · exact ((isCompact_compactCovering L n).image (openOverlapGlueInl_isOpenEmbedding e).continuous).union
      ((isCompact_compactCovering R n).image (openOverlapGlueInr_isOpenEmbedding e).continuous)
  · refine eq_univ_of_forall fun z => ?_
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : x ∈ ⋃ n, compactCovering L n := (iUnion_compactCovering L).symm ▸ mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, Or.inl (mem_image_of_mem _ hn)⟩
    · have hy : y ∈ ⋃ n, compactCovering R n := (iUnion_compactCovering R).symm ▸ mem_univ y
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨n, Or.inr (mem_image_of_mem _ hn)⟩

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
        (∀ x : U, ∀ h : f x.val = a, (e x).val = (D ⟨x.val, h⟩).val) ∧
        ∃ F : OpenOverlapGlue e → ℝ,
          ContMDiff (J (I → ℝ)) R ∞ F ∧
          (∀ x, F (openOverlapGlueInl e x) = f x.val) ∧ (∀ y, F (openOverlapGlueInr e y) = g y.val) ∧
          IsCompact (F ⁻¹' Icc t₀ t₁) ∧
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
  obtain ⟨e, he, hei, hHaus, _, _, hD, F, hF, hLeft, hRight, hCrit, hComp⟩ :=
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
  refine ⟨e, he, hei, hHaus, openOverlapGlue_sigmaCompact e, hD, F, hF, hLeft, hRight,
    hCompact, ?_, ?_, ?_⟩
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
