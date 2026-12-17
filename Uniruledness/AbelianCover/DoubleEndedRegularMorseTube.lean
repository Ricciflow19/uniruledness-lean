import Uniruledness.AbelianCover.OneEndHeightTubeAlignment
import Uniruledness.AbelianCover.RegularTubeMatchedFrames
import Uniruledness.AbelianCover.QuadraticMorseOrientationCorrection
import Uniruledness.AbelianCover.CompactOrbitChartGluing

/-! Join the regular orbit tube to both endpoint height
charts, allowing an orientation correction which preserves
the transverse Morse quadratic form. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev J := (Model ℝ).prod (Model (E × V))

private inductive TubeChart
  | lower
  | middle
  | upper

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 1500 in
/-- The smooth tube on a regular height interval can be
aligned to both endpoint charts. Its upper chart can be
reparametrized by a linear isometry of the transverse
quadratic form to arrange compatible frame orientations. -/
theorem exists_double_ended_regular_morse_tube
    (hDim : 1 < Module.finrank ℝ (E × V)) (hNontrivial : Nontrivial E ∨ Nontrivial V)
    (f : M → ℝ) (C T₀ T₁ : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hC : ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ C.symm C.target)
    (hT₀ : ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ T₁.symm T₁.target)
    (hHeightC : ∀ z ∈ C.source, f (C z) = z.1)
    (hHeight₀ : ∀ z ∈ T₀.source, f (T₀ z) = z.1)
    (hHeight₁ : ∀ z ∈ T₁.source, f (T₁ z) = z.1)
    {a b : ℝ} (hab : a < b) (hCenterC : Icc a b ×ˢ ({0} : Set (E × V)) ⊆ C.source)
    (hCenter₀ : ∀ᶠ t in 𝓝 a, (t, 0) ∈ C.source ∧ (t, 0) ∈ T₀.source ∧ C (t, 0) = T₀ (t, 0))
    (hCenter₁ : ∀ᶠ t in 𝓝 b, (t, 0) ∈ C.source ∧ (t, 0) ∈ T₁.source ∧ C (t, 0) = T₁ (t, 0)) :
    ∃ (R : (E × V) ≃L[ℝ] (E × V)) (r : ℝ) (U : Set ℝ)
      (S : OpenPartialHomeomorph (ℝ × (E × V)) M),
      (∀ z, quadraticMorseFunction (R z) = quadraticMorseFunction z) ∧
      0 < r ∧ IsOpen U ∧ Icc a b ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ S S.source ∧
      ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = z.1) ∧ (∀ t ∈ Icc a b, S (t, 0) = C (t, 0)) ∧
      ((S : ℝ × (E × V) → M) =ᶠ[𝓝 (a, 0)] T₀) ∧
      ((S : ℝ × (E × V) → M) =ᶠ[𝓝 (b, 0)] fun z => T₁ (z.1, R z.2)) := by
  obtain ⟨A₀, d₀, hd₀, hAlign₀⟩ := exists_switchable_height_tube_alignment f C T₀ hC hCi hT₀ hTi₀
    hHeightC hHeight₀ a hCenter₀
  obtain ⟨A₁, d₁, hd₁, hAlign₁⟩ := exists_switchable_height_tube_alignment f C T₁ hC hCi hT₁ hTi₁
    hHeightC hHeight₁ b hCenter₁
  obtain ⟨R, hQ, hOrientation⟩ :=
    exists_quadraticMorse_frame_orientation_correction hNontrivial A₀.symm A₁.symm
  let d := min d₀ (min d₁ ((b - a) / 3))
  have hd : 0 < d := lt_min hd₀ (lt_min hd₁ (div_pos (sub_pos.mpr hab) (by norm_num)))
  have hd₀' : d ≤ d₀ := min_le_left _ _
  have hd₁' : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hSeparated : a + d < b - d := by
    have hd' : d ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let α₀ (t : ℝ) := Real.smoothTransition ((t - (a + d / 6)) / (d / 6))
  let α₁ (t : ℝ) := Real.smoothTransition (((b - d / 6) - t) / (d / 6))
  have hα₀ : ContDiff ℝ ∞ α₀ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hα₁ : ContDiff ℝ ∞ α₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  obtain ⟨r₀, W₀, S₀, hr₀, _, hW₀, hSrc₀, hS₀, hSi₀, hHeightS₀, hMid₀, hEnd₀⟩ :=
    hAlign₀ α₀ hα₀ (fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  obtain ⟨r₁, W₁, S₁, hr₁, _, hW₁, hSrc₁, hS₁, hSi₁, hHeightS₁, hMid₁, hEnd₁⟩ :=
    hAlign₁ α₁ hα₁ (fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  obtain ⟨rC, WC, SC, hrC, _, hWC, hSrcC, hSC, hSiC, hHeightSC, hMidC, hEndC⟩ :=
    exists_regular_tube_with_matched_frames hDim f C hC hCi hHeightC isCompact_Icc hCenterC
      A₀.symm (R.trans A₁.symm) hOrientation hSeparated
  let P := ((Homeomorph.refl ℝ).prodCongr R.toHomeomorph).toOpenPartialHomeomorph
  let S₁' := P.trans S₁
  have hP : ContMDiff (J (E := E) (V := V)) (J (E := E) (V := V)) ∞ P :=
    contMDiff_fst.prodMk (R.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  have hPi : ContMDiff (J (E := E) (V := V)) (J (E := E) (V := V)) ∞ P.symm :=
    contMDiff_fst.prodMk (R.symm.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  have hS₁' : ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ S₁' S₁'.source :=
    hS₁.comp hP.contMDiffOn inter_subset_right
  have hSi₁' : ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ S₁'.symm S₁'.target :=
    hPi.comp_contMDiffOn (hSi₁.mono inter_subset_left)
  let Sg : TubeChart → OpenPartialHomeomorph (ℝ × (E × V)) M
    | .lower => S₀
    | .middle => SC
    | .upper => S₁'
  let U₀ := S₀.source ∩ Prod.fst ⁻¹' Ioo (a - d) (a + d)
  let UC := SC.source ∩ Prod.fst ⁻¹' Ioo (a + d / 2) (b - d / 2)
  let U₁ := S₁'.source ∩ Prod.fst ⁻¹' Ioo (b - d) (b + d)
  let Ug : TubeChart → Set (ℝ × (E × V))
    | .lower => U₀
    | .middle => UC
    | .upper => U₁
  have hOpen (i : TubeChart) : IsOpen (Ug i) := by
    cases i
    · exact S₀.open_source.inter (isOpen_Ioo.preimage continuous_fst)
    · exact SC.open_source.inter (isOpen_Ioo.preimage continuous_fst)
    · exact S₁'.open_source.inter (isOpen_Ioo.preimage continuous_fst)
  have hSub (i : TubeChart) : Ug i ⊆ (Sg i).source := by cases i <;> exact inter_subset_left
  have hSm (i : TubeChart) : ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ (Sg i) (Sg i).source := by
    cases i
    · exact hS₀
    · exact hSC
    · exact hS₁'
  have hSi (i : TubeChart) : ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ (Sg i).symm (Sg i).target := by
    cases i
    · exact hSi₀
    · exact hSiC
    · exact hSi₁'
  have hAgree₀ : EqOn S₀ SC (U₀ ∩ UC) := by
    intro z hz
    have hLow : a + d / 2 < z.1 := hz.2.2.1
    have hHigh : z.1 < a + d := hz.1.2.2
    have hα : α₀ z.1 = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < d / 6)).mpr (by linarith))
    exact ((hEnd₀ z hz.1.1).2 hα).trans ((hEndC z).1 hHigh.le).symm
  have hAgree₁ : EqOn S₁' SC (U₁ ∩ UC) := by
    intro z hz
    have hLow : b - d < z.1 := hz.1.2.1
    have hHigh : z.1 < b - d / 2 := hz.2.2.2
    have hα : α₁ z.1 = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < d / 6)).mpr (by linarith))
    have hEq := (hEnd₁ (P z) hz.1.1.2).2 hα
    exact hEq.trans ((hEndC z).2 hLow.le).symm
  have hDisjoint (z : ℝ × (E × V)) (hz₀ : z ∈ U₀) (hz₁ : z ∈ U₁) : False :=
    (hz₁.2.1.trans hz₀.2.2).not_ge hSeparated.le
  have hAgree (i j : TubeChart) : EqOn (Sg i) (Sg j) (Ug i ∩ Ug j) := by
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact hAgree₀
    · intro z hz
      exact False.elim (hDisjoint z hz.1 hz.2)
    · intro z hz
      exact (hAgree₀ ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
    · intro z hz
      exact (hAgree₁ ⟨hz.2, hz.1⟩).symm
    · intro z hz
      exact False.elim (hDisjoint z hz.2 hz.1)
    · exact hAgree₁
    · exact fun _ _ => rfl
  have hIn₀ (t : ℝ) (ht : t ∈ Ioo (a - d) (a + d)) : (t, 0) ∈ U₀ := by
    have hW := hW₀ (show t ∈ Icc (a - d₀) (a + d₀) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hSrc : (t, (0 : E × V)) ∈ S₀.source := by
      rw [hSrc₀]
      exact ⟨hW, mem_ball_self hr₀⟩
    exact ⟨hSrc, ht⟩
  have hIn₁ (t : ℝ) (ht : t ∈ Ioo (b - d) (b + d)) : (t, 0) ∈ U₁ := by
    have hW := hW₁ (show t ∈ Icc (b - d₁) (b + d₁) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hSrc : (t, (0 : E × V)) ∈ S₁.source := by
      rw [hSrc₁]
      exact ⟨hW, mem_ball_self hr₁⟩
    have hP₀ : P (t, 0) = (t, 0) := by change (t, R 0) = (t, 0); rw [map_zero]
    refine ⟨⟨mem_univ _, ?_⟩, ht⟩
    change P (t, 0) ∈ S₁.source
    rwa [hP₀]
  have hCover (t : ℝ) (ht : t ∈ Icc a b) : ∃ j, (t, (0 : E × V)) ∈ Ug j := by
    by_cases hl : t < a + d
    · exact ⟨.lower, hIn₀ t ⟨by linarith [ht.1], hl⟩⟩
    by_cases hu : b - d < t
    · exact ⟨.upper, hIn₁ t ⟨hu, by linarith [ht.2]⟩⟩
    have hSrc : (t, (0 : E × V)) ∈ SC.source := hSrcC.symm ▸ ⟨hWC ht, mem_ball_self hrC⟩
    exact ⟨.middle, ⟨hSrc, by
      change t ∈ Ioo (a + d / 2) (b - d / 2)
      exact ⟨by linarith [not_lt.mp hl], by linarith [not_lt.mp hu]⟩⟩⟩
  have hCenter (j : TubeChart) (t : ℝ) (_ : t ∈ Icc a b) (ht : (t, 0) ∈ Ug j) :
      Sg j (t, 0) = C (t, 0) := by
    cases j
    · exact hMid₀ t ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    · exact hMidC t
    · change S₁ (t, R 0) = C (t, 0)
      rw [map_zero]
      exact hMid₁ t ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
  have hInj : InjOn (fun t : ℝ => C (t, 0)) (Icc a b) := by
    intro t ht s hs he
    exact (hHeightC (t, 0) (hCenterC ⟨ht, mem_singleton _⟩)).symm.trans
      ((congrArg f he).trans (hHeightC (s, 0) (hCenterC ⟨hs, mem_singleton _⟩)))
  obtain ⟨r, U, S, hr, hU, hKU, hSrc, hSU, hS, hSi', hMid, hPatch⟩ :=
    exists_glued_chart_along_compact_orbit_of_model (J (E := E) (V := V)) Sg Ug
      hOpen hSub hSm hSi hAgree isCompact_Icc (fun t => C (t, 0)) hInj hCover hCenter
  refine ⟨R, r, U, S, hQ, hr, hU, hKU, hSrc, hS, hSi', ?_, hMid, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hSU hz)
    rw [hPatch j ⟨hz, hj⟩]
    cases j
    · exact hHeightS₀ z hj.1
    · exact hHeightSC z hj.1
    · exact hHeightS₁ (P z) hj.1.2
  · have haS : (a, (0 : E × V)) ∈ S.source := hSrc.symm ▸ ⟨hKU ⟨le_rfl, hab.le⟩, mem_ball_self hr⟩
    have ha₀ := hIn₀ a ⟨by linarith, by linarith⟩
    filter_upwards [S.open_source.eventually_mem haS, (hOpen .lower).eventually_mem ha₀,
      (isOpen_Iio.preimage continuous_fst).eventually_mem
        (show (a, (0 : E × V)).1 < a + d / 6 by simp; positivity)] with z hz hzu hzcut
    have hα : α₀ z.1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzcut.le) (by positivity))
    exact (hPatch .lower ⟨hz, hzu⟩).trans ((hEnd₀ z hzu.1).1 hα)
  · have hbS : (b, (0 : E × V)) ∈ S.source := hSrc.symm ▸ ⟨hKU ⟨hab.le, le_rfl⟩, mem_ball_self hr⟩
    have hb₁ := hIn₁ b ⟨by linarith, by linarith⟩
    filter_upwards [S.open_source.eventually_mem hbS, (hOpen .upper).eventually_mem hb₁,
      (isOpen_Ioi.preimage continuous_fst).eventually_mem
        (show b - d / 6 < (b, (0 : E × V)).1 by simp; positivity)] with z hz hzu hzcut
    have hα : α₁ z.1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzcut.le) (by positivity))
    exact (hPatch .upper ⟨hz, hzu⟩).trans ((hEnd₁ (P z) hzu.1.2).1 hα)

end

end Uniruledness.AbelianCover
