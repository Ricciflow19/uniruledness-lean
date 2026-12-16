import Uniruledness.AbelianCover.NormalizationMorseCoreWithoutMinima
import Uniruledness.AbelianCover.MorseBirthAtPSCCut

/-! Insert an auxiliary index-two and index-three pair at
the normalization PSC cut and keep the marked core. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval Topology.Homotopy

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev Zcorn := 𝓘(ℝ, Zmodel)
private abbrev S := sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

local instance : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance : IsManifold Zcorn ω Z := normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 1800 in
/-- An auxiliary consecutive index-two and index-three
pair can be placed on opposite sides of the PSC cut. The
modified core retains the same marked relative topology. -/
theorem exists_normalization_morse_core_with_auxiliary_pair_at_psc_cut
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (g : puncturedManifoldOpen p → ℝ) (a b c : ℝ) (hab : a < b) (x y : puncturedManifoldOpen p),
      a < g x ∧ g x < c ∧ c < g y ∧ g y < b ∧
      mfderiv J R g x = 0 ∧ mfderiv J R g y = 0 ∧
      morseCriticalIndex («I» := Fin 7) g x = 2 ∧ morseCriticalIndex («I» := Fin 7) g y = 3 ∧
      (∀ w, mfderiv J R g w = 0 → g w ∈ Icc (g x) (g y) → w = x ∨ w = y) ∧
      ContMDiff J R ∞ g ∧ (∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u)) ∧
      {w | mfderiv J R g w = 0}.Finite ∧ InjOn g {w | mfderiv J R g w = 0} ∧
      (∀ w, mfderiv J R g w = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) g w) 0).det) ∧
      (∀ w, g w = c → mfderiv J R g w ≠ 0) ∧
      (∀ w, mfderiv J R g w = 0 → g w ∈ Icc a c →
        morseCriticalIndex («I» := Fin 7) g w ∈ Icc (1 : ℕ) 2) ∧
      (∀ w, mfderiv J R g w = 0 → g w ∈ Icc c b → 3 ≤ morseCriticalIndex («I» := Fin 7) g w) ∧
      ∃ (L : HeightProductCollar J Zcorn (P := Z) g a)
        (_ : HeightProductCollar J (𝓡 6) (P := S) g b)
        (D : RegularLevelAtlas («I» := Fin 7) (-g) (-c) 6),
      D.HasPositiveScalarCurvature ∧
      let K := g ⁻¹' Icc a b
      let i := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
      SimplyConnectedSpace (g ⁻¹' Icc a c) ∧ SimplyConnectedSpace K ∧
      ∀ (u : C(I^(Fin 2), K)) (v : C(Cube.boundary (Fin 2), Z)),
        (∀ z : Cube.boundary (Fin 2), u z.val = i (v z)) →
        ∃ j : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), j z.val = v z) ∧
          u.HomotopicRel (i.comp j) (Cube.boundary (Fin 2)) := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
  let := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
  let : SecondCountableTopology (EuclideanHalfSpace (6 + 1)) := (𝓡∂ (6 + 1)).secondCountableTopology
  let : SecondCountableTopology C.carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace (6 + 1)) C.carrier
  let X := puncturedManifoldOpen p
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin (6 + 1) → ℝ) X
  let : SigmaCompactSpace X := inferInstance
  obtain ⟨f, a, b, c, hab, hc, hf, hCompact, hFin, hInj, hMorse, _, hRc, hLow, hHigh, _, _, L, U, A₀, _, hPSC,
    _, hCore, hDisks⟩ := exists_normalization_punctured_morse_core_with_ordered_minimum_free_psc_cut C h₂ hCover p
  let F : Set X := f ⁻¹' Icc a b
  let : SimplyConnectedSpace F := hCore
  let i : C(Z, F) := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
  let j : C(S, F) := U.levelSectionInBand (l := a) (u := b) ⟨hab.le, le_rfl⟩
  let z : Z := normalizationExceptionalWallSphere OnePoint.infty
  let s : S := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hA : a ∈ range (fun x : F => f x.val) := ⟨i z, L.height_eq (z, ⟨a, L.level_mem⟩)⟩
  have hB : b ∈ range (fun x : F => f x.val) := ⟨j s, U.height_eq (s, ⟨b, U.level_mem⟩)⟩
  have hRange := isPreconnected_range (hf.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : F → X)))
  obtain ⟨v, hv⟩ := hRange.Icc_subset hA hB (Ioo_subset_Icc_self hc)
  obtain ⟨δ, hδ, hδCut⟩ := exists_larger_interval_with_same_finite_points (hFin.image f)
    (le_rfl : c ≤ c)
  let ε := min δ (min ((c - a) / 2) ((b - c) / 2))
  have hε : 0 < ε := lt_min hδ (lt_min (half_pos (sub_pos.mpr hc.1)) (half_pos (sub_pos.mpr hc.2)))
  let l := c - ε
  let u := c + ε
  have hal : a < l := by
    have he := (min_le_right δ _).trans (min_le_left ((c - a) / 2) ((b - c) / 2))
    dsimp [l, ε]
    linarith [hc.1]
  have hub : u < b := by
    have he := (min_le_right δ _).trans (min_le_right ((c - a) / 2) ((b - c) / 2))
    dsimp [u, ε]
    linarith [hc.2]
  have hlc : l < c := by dsimp [l]; linarith
  have hcu : c < u := by dsimp [u]; linarith
  have hRegular (w : X) (hw : f w ∈ Icc l u) : mfderiv J R f w ≠ 0 := by
    intro hCrit
    have he : ε ≤ δ := min_le_left _ _
    have hH : f w ∈ Icc (c - δ) (c + δ) :=
      Icc_subset_Icc (by dsimp [l]; linarith) (by dsimp [u]; linarith) hw
    have hW := hδCut ⟨⟨w, hCrit, rfl⟩, hH⟩
    have hEq : f w = c := hW.2.antisymm hW.1
    exact hRc w hEq hCrit
  obtain ⟨g, K, x, y, c', D, hg, hCg, hK, _, hEq, hFK, hGK, hc', hlx, hxc, hcy, hyu, hR, hPSC',
    hCrit, hGerm, hX, hY, hIX, hIY⟩ :=
    exists_psc_cut_between_new_index_two_and_three f hf hCompact ⟨hlc, hcu⟩ hRegular hv isOpen_univ
      (mem_univ _) (by norm_num : 3 ≤ 6) (Fintype.card_fin 7) A₀ hPSC
  have hOut (w : X) (hw : mfderiv J R f w = 0) : g w ∉ Icc l u :=
    fun he => hRegular w ((hGerm w hw).eq_of_nhds ▸ he) hw
  have hXY (w : X) (hw : w ∈ ({x, y} : Set X)) : g w ∈ Icc l u := by
    rcases hw with rfl | rfl
    · exact ⟨hlx.le, (hxc.trans (hcy.trans hyu)).le⟩
    · exact ⟨(hlx.trans (hxc.trans hcy)).le, hyu.le⟩
  have hCases (w : X) (hw : mfderiv J R g w = 0) : mfderiv J R f w = 0 ∨ w = x ∨ w = y := by
    have h : w ∈ {w | mfderiv J R g w = 0} := hw
    rw [hCrit] at h
    exact h
  have hOther (w : X) (hw : mfderiv J R f w = 0) :=
    centeredMorseHessian_eq_of_add_constant_germ («I» := Fin 7)
      (show g =ᶠ[𝓝 w] fun q => f q + 0 from (hGerm w hw).mono fun q h => h.trans (add_zero (f q)).symm)
  have hCritX : mfderiv J R g x = 0 := by
    change x ∈ {w | mfderiv J R g w = 0}; rw [hCrit]; exact Or.inr (Or.inl rfl)
  have hCritY : mfderiv J R g y = 0 := by
    change y ∈ {w | mfderiv J R g w = 0}; rw [hCrit]; exact Or.inr (Or.inr rfl)
  have hOnly (w : X) (hw : mfderiv J R g w = 0) (hB : g w ∈ Icc (g x) (g y)) : w = x ∨ w = y :=
    (hCases w hw).resolve_left fun he => hOut w he ⟨hlx.le.trans hB.1, hB.2.trans hyu.le⟩
  have hLow' (w : X) (hw : mfderiv J R g w = 0) (hB : g w ∈ Icc a c') :
      morseCriticalIndex («I» := Fin 7) g w ∈ Icc (1 : ℕ) 2 := by
    rcases hCases w hw with hF | rfl | rfl
    · have hLw : g w < l := lt_of_not_ge fun he => hOut w hF ⟨he, hB.2.trans hc'.2.le⟩
      have hVal : g w = f w := (hGerm w hF).eq_of_nhds
      rw [morseCriticalIndex_eq_of_hessian_eq (hOther w hF)]
      exact hLow w hF (hVal ▸ ⟨hB.1, (hLw.trans hlc).le⟩)
    · rw [hIX]
      decide
    · exact (hB.2.not_gt hcy).elim
  have hHigh' (w : X) (hw : mfderiv J R g w = 0) (hB : g w ∈ Icc c' b) :
      3 ≤ morseCriticalIndex («I» := Fin 7) g w := by
    rcases hCases w hw with hF | rfl | rfl
    · have hUw : u < g w := lt_of_not_ge fun he => hOut w hF ⟨hc'.1.le.trans hB.1, he⟩
      have hVal : g w = f w := (hGerm w hF).eq_of_nhds
      rw [morseCriticalIndex_eq_of_hessian_eq (hOther w hF)]
      exact hHigh w hF (hVal ▸ ⟨(hcu.trans hUw).le, hB.2⟩)
    · exact (hB.1.not_gt hxc).elim
    · rw [hIY]
  have hXIn := hXY x (Or.inl rfl)
  have hYIn := hXY y (Or.inr rfl)
  have hInj' : InjOn g {w | mfderiv J R g w = 0} := by
    intro v hv w hw he
    rcases hCases v hv with hF | rfl | rfl <;> rcases hCases w hw with hG | rfl | rfl
    · exact hInj hF hG (((hGerm v hF).eq_of_nhds).symm.trans (he.trans (hGerm w hG).eq_of_nhds))
    · exact (hOut v hF (he.symm ▸ hXIn)).elim
    · exact (hOut v hF (he.symm ▸ hYIn)).elim
    · exact (hOut w hG (he ▸ hXIn)).elim
    · rfl
    · exact ((hxc.trans hcy).ne he).elim
    · exact (hOut w hG (he ▸ hYIn)).elim
    · exact ((hxc.trans hcy).ne he.symm).elim
    · rfl
  have hMorse' (w : X) (hw : mfderiv J R g w = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) g w) 0).det := by
    rcases hCases w hw with h | rfl | rfl
    · rw [hOther w h]
      exact hMorse w h
    · exact hX
    · exact hY
  have hFin' : {w | mfderiv J R g w = 0}.Finite := hCrit.symm ▸ hFin.union ((finite_singleton y).insert x)
  have hSupportF := hFK.mono_right (Ioo_subset_Ioo hal.le hub.le)
  have hSupportG := hGK.mono_right (Ioo_subset_Ioo hal.le hub.le)
  have hOutside (r : ℝ) (hr : r ≤ a ∨ b ≤ r) : r ∉ f '' K ∧ r ∉ g '' K := by
    have hNot : r ∉ Ioo a b := fun h => hr.elim (fun he => he.not_gt h.1) (fun he => he.not_gt h.2)
    exact ⟨fun ⟨w, hw, he⟩ => hNot (he ▸ hSupportF hw), fun ⟨w, hw, he⟩ => hNot (he ▸ hSupportG hw)⟩
  obtain ⟨L', hMark⟩ := L.exists_of_eqOn_compl hK hf.continuous hEq
    (hOutside a (Or.inl le_rfl)).1 (hOutside a (Or.inl le_rfl)).2
  obtain ⟨U', _⟩ := U.exists_of_eqOn_compl hK hf.continuous hEq
    (hOutside b (Or.inr le_rfl)).1 (hOutside b (Or.inr le_rfl)).2
  have hBand := (height_bands_eq_of_eq_off_support_in_open_height_window f g hEq hSupportF hSupportG).2
  have hSC : SimplyConnectedSpace (g ⁻¹' Icc a b) := hBand.symm ▸ hCore
  have hRa (w : X) (hw : g w = a) : mfderiv J R g w ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hg L'.region L'.interval L'.identify L'.height_eq
      ⟨w, L'.covers_level w hw⟩
  have hRb (w : X) (hw : g w = b) : mfderiv J R g w ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hg U'.region U'.interval U'.identify U'.height_eq
      ⟨w, U'.covers_level w hw⟩
  have hAc : a < c' := hal.trans hc'.1
  have hCb : c' < b := hc'.2.trans hub
  let v₀ := L'.levelSectionInBand (l := a) (u := c') ⟨le_rfl, hAc.le⟩ z
  have hSCL := simplyConnectedSpace_lower_morse_band_of_high_indices g hg hCg hFin' hInj' hMorse'
    hAc hCb hRa hRb hR (fun w hb hw => hHigh' w hw hb) ⟨v₀.val, v₀.property⟩ hSC
  refine ⟨g, a, b, c', hab, x, y, hal.trans hlx, hxc, hcy, hyu.trans hub, hCritX, hCritY, hIX, hIY, hOnly,
    hg, hCg, hFin', hInj', hMorse', hR, hLow', hHigh', L', U', D, hPSC', hSCL, hSC, ?_⟩
  let i' := L'.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
  let P := Homeomorph.setCongr hBand
  let F₀ : C(g ⁻¹' Icc a b, f ⁻¹' Icc a b) := ⟨P, P.continuous⟩
  let G₀ : C(f ⁻¹' Icc a b, g ⁻¹' Icc a b) := ⟨P.symm, P.symm.continuous⟩
  have hMark' (w : Z) : F₀ (i' w) = i w := Subtype.ext (hMark w)
  intro u₀ v₁ hv₁
  obtain ⟨j₀, hj₀, H⟩ := hDisks (F₀.comp u₀) v₁
    (fun w => (congrArg F₀ (hv₁ w)).trans (hMark' (v₁ w)))
  have hInv : G₀.comp (F₀.comp u₀) = u₀ := ContinuousMap.ext fun w => P.symm_apply_apply (u₀ w)
  have hCentral : G₀.comp (i.comp j₀) = i'.comp j₀ :=
    ContinuousMap.ext fun w => (congrArg P.symm (hMark' (j₀ w)).symm).trans (P.symm_apply_apply (i' (j₀ w)))
  exact ⟨j₀, hj₀, hInv ▸ hCentral ▸ H.comp_continuousMap G₀⟩

end

end Uniruledness.AbelianCover
