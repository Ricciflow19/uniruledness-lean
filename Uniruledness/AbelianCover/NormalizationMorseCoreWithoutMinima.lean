import Uniruledness.AbelianCover.NormalizationMorseCoreIndexCutPSC
import Uniruledness.AbelianCover.OrderedMorseBandZeroOneCut
import Uniruledness.AbelianCover.ZeroOneMorseBandWithoutMinima
import Uniruledness.AbelianCover.HeightChangeAtRegularLevels

/-! Remove the minima on the actual normalization-to-PSC
band while retaining the marked topology of the full core. -/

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

set_option maxHeartbeats 17000000 in
set_option maxRecDepth 1800 in
/-- From the incoming normalization to the PSC section,
the ordered Morse height can be chosen to have only
indices one and two. Both collars, simple connectivity,
and the full core's marked relative disk property remain. -/
theorem exists_normalization_punctured_morse_core_with_ordered_minimum_free_psc_cut
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (g : puncturedManifoldOpen p → ℝ) (a b c : ℝ) (hab : a < b),
      c ∈ Ioo a b ∧ ContMDiff J R ∞ g ∧ (∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u)) ∧
      {x | mfderiv J R g x = 0}.Finite ∧ InjOn g {x | mfderiv J R g x = 0} ∧
      (∀ x, mfderiv J R g x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) g x) 0).det) ∧
      (∀ x y, mfderiv J R g x = 0 → mfderiv J R g y = 0 → g x < g y →
        morseCriticalIndex («I» := Fin 7) g x ≤ morseCriticalIndex («I» := Fin 7) g y) ∧
      (∀ x, g x = c → mfderiv J R g x ≠ 0) ∧
      (∀ x, mfderiv J R g x = 0 → g x ∈ Icc a c →
        morseCriticalIndex («I» := Fin 7) g x ∈ Icc (1 : ℕ) 2) ∧
      (∀ x, mfderiv J R g x = 0 → g x ∈ Icc c b → 3 ≤ morseCriticalIndex («I» := Fin 7) g x) ∧
      SimplyConnectedSpace (g ⁻¹' Iic a) ∧ SimplyConnectedSpace (g ⁻¹' Iic b) ∧
      ∃ (L : HeightProductCollar J Zcorn (P := Z) g a)
        (_ : HeightProductCollar J (𝓡 6) (P := S) g b)
        (D : RegularLevelAtlas («I» := Fin 7) (-g) (-c) 6),
      L.CoversLowerSublevel ∧ D.HasPositiveScalarCurvature ∧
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
  obtain ⟨f, a, b, hab, hf, hCompact, hFin, hInj, hMorse, hOrder, L, U, hL, hCore, hDisks⟩ :=
    exists_normalization_punctured_index_ordered_morse_core_with_full_lower_collar C h₂ hCover p
  let : SimplyConnectedSpace Z := normalizationComplexPoints_simplyConnected
  have hFLower := L.simplyConnected_lower_sublevel hL hf.continuous
  obtain ⟨H, _⟩ := L.exists_retract_to_band hL hf.continuous hab.le
  have hFUpper := H.simplyConnectedSpace_iff.mpr hCore
  have hRa (x : X) (hx : f x = a) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf L.region L.interval L.identify L.height_eq
      ⟨x, L.covers_level x hx⟩
  have hRb (x : X) (hx : f x = b) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf U.region U.interval U.identify U.height_eq
      ⟨x, U.covers_level x hx⟩
  obtain ⟨c, hc, D, hPSC, hRegC, hHigh⟩ := exists_psc_at_high_index_cut_below_round_end f hf hab
    (Fintype.card_fin 7) (by norm_num : 1 < 6) hCompact hFin hInj hRa hMorse hOrder U
  have hUpper (x : X) (hx : f x ∈ Icc c b) (hCrit : mfderiv J R f x = 0) :
      3 ≤ morseCriticalIndex («I» := Fin 7) f x :=
    (hHigh x hCrit ⟨hc.1.le.trans hx.1, hx.2⟩).mp
      (hx.1.lt_of_ne (fun h => hRegC x h.symm hCrit))
  let y : Z := normalizationExceptionalWallSphere OnePoint.infty
  let x := L.levelSectionInBand (l := a) (u := c) ⟨le_rfl, hc.1.le⟩ y
  have hIn : (f ⁻¹' {a}).Nonempty := ⟨x.val, L.height_eq (y, ⟨a, L.level_mem⟩)⟩
  let : SimplyConnectedSpace (f ⁻¹' Icc a c) :=
    simplyConnectedSpace_lower_morse_band_of_high_indices f hf hCompact hFin hInj hMorse
      hc.1 hc.2 hRa hRb hRegC hUpper ⟨x.val, x.property⟩ hCore
  obtain ⟨t, ht, hRt, _, hPath, hCut⟩ :=
    exists_pathConnected_zero_one_cut_of_index_ordered_morse_band f hf hCompact hFin hInj hMorse
      hc.1 hRa hRegC hOrder hIn inferInstance
  have hLow (w : X) (hw : mfderiv J R f w = 0) (hwBand : f w ∈ Icc a t) :
      morseCriticalIndex («I» := Fin 7) f w < 2 :=
    (hCut w hw ⟨hwBand.1, hwBand.2.trans ht.2.le⟩).1.mp
      (hwBand.2.lt_of_ne (fun he => hRt w he hw))
  obtain ⟨g, hg, hCg, ⟨K, hK, hEq, hFK, hGK⟩, hSub, hGerm, hOne⟩ :=
    exists_remove_all_minima_in_connected_zero_one_morse_band f hf hCompact hFin hInj hMorse
      ht.1 hPath.isConnected.isPreconnected hRa hRt hOrder hLow hIn (by norm_num : 1 < 6) (Fintype.card_fin 7)
  have hOutside (r : ℝ) (hr : r ≤ a ∨ t ≤ r) : r ∉ f '' K ∧ r ∉ g '' K := by
    have hNot : r ∉ Ioo a t := fun h => hr.elim (fun he => he.not_gt h.1) (fun he => he.not_gt h.2)
    exact ⟨fun ⟨w, hw, he⟩ => hNot (he ▸ hFK hw), fun ⟨w, hw, he⟩ => hNot (he ▸ hGK hw)⟩
  obtain ⟨L', hL', hFull⟩ := L.exists_of_eqOn_compl_preserving_lower_coverage hK hf.continuous hEq
    (hOutside a (Or.inl le_rfl)).1 (hOutside a (Or.inl le_rfl)).2
  obtain ⟨U', _⟩ := U.exists_of_eqOn_compl hK hf.continuous hEq
    (hOutside b (Or.inr (ht.2.trans hc.2).le)).1 (hOutside b (Or.inr (ht.2.trans hc.2).le)).2
  have hFEq (w : X) : f w = c ↔ g w = c := by
    have hOut := hOutside c (Or.inr ht.2.le)
    exact ⟨fun he => (hEq (fun hw => hOut.1 ⟨w, hw, he⟩)).trans he,
      fun he => (hEq (fun hw => hOut.2 ⟨w, hw, he⟩)).symm.trans he⟩
  have hGReg (w : X) (hw : g w = c) : mfderiv J R g w ≠ 0 := by
    have hNot : w ∉ K := fun he => (hOutside c (Or.inr ht.2.le)).2 ⟨w, he, hw⟩
    have hNear : g =ᶠ[𝓝 w] f := (hK.isClosed.isOpen_compl.eventually_mem hNot).mono hEq
    rw [hNear.mfderiv_eq]
    exact hRegC w ((hFEq w).mpr hw)
  have hNegReg (w : X) (hw : (-g) w = -c) : mfderiv J R (-g) w ≠ 0 := by
    let dg : (Fin 7 → ℝ) →L[ℝ] ℝ := mfderiv J R (-g) w
    let df : (Fin 7 → ℝ) →L[ℝ] ℝ := mfderiv J R g w
    have he : dg = -df := mfderiv_neg
    change dg ≠ 0
    rw [he, neg_ne_zero]
    exact hGReg w (neg_injective hw)
  obtain ⟨D'⟩ := exists_regularLevelAtlas (-g) (-c) 6 (Fintype.card_fin 7) hg.neg hNegReg
  have hPSC' := D.psc_of_same_level D' (fun w =>
    show -f w = -c ↔ -g w = -c from (neg_inj).trans ((hFEq w).trans (neg_inj).symm)) hPSC
  have hEqC : g ⁻¹' Icc a c = f ⁻¹' Icc a c :=
    (height_bands_eq_of_eq_off_support_in_open_height_window f g hEq
      (hFK.mono_right (Ioo_subset_Ioo_right ht.2.le)) (hGK.mono_right (Ioo_subset_Ioo_right ht.2.le))).2
  have hEqB : g ⁻¹' Icc a b = f ⁻¹' Icc a b :=
    (height_bands_eq_of_eq_off_support_in_open_height_window f g hEq
      (hFK.mono_right (Ioo_subset_Ioo_right (ht.2.trans hc.2).le))
      (hGK.mono_right (Ioo_subset_Ioo_right (ht.2.trans hc.2).le))).2
  have hGLower : SimplyConnectedSpace (g ⁻¹' Iic a) :=
    (height_sublevels_eq_outside_open_height_window f g hEq hFK hGK (Or.inl le_rfl)).symm ▸ hFLower
  have hGUpper : SimplyConnectedSpace (g ⁻¹' Iic b) :=
    (height_sublevels_eq_outside_open_height_window f g hEq hFK hGK
      (Or.inr (ht.2.trans hc.2).le)).symm ▸ hFUpper
  have hHess (w : X) (hw : mfderiv J R g w = 0) :=
    centeredMorseHessian_eq_of_add_constant_germ («I» := Fin 7)
      (show g =ᶠ[𝓝 w] fun q => f q + 0 from (hGerm w hw).mono fun q he => he.trans (add_zero (f q)).symm)
  have hIdx (w : X) (hw : mfderiv J R g w = 0) :
      morseCriticalIndex («I» := Fin 7) g w = morseCriticalIndex («I» := Fin 7) f w :=
    morseCriticalIndex_eq_of_hessian_eq (hHess w hw)
  refine ⟨g, a, b, c, hab, hc, hg, hCg, hFin.subset hSub, ?_, ?_, ?_, hGReg, ?_, ?_, hGLower, hGUpper,
    L', U', D', hFull hL (fun x hx => (hFK hx).1) (fun x hx => (hGK hx).1), hPSC', hEqC.symm ▸ inferInstance, hEqB.symm ▸ hCore, ?_⟩
  · intro v hv w hw he
    exact hInj (hSub hv) (hSub hw) (((hGerm v hv).eq_of_nhds).symm.trans (he.trans (hGerm w hw).eq_of_nhds))
  · intro w hw
    rw [hHess w hw]
    exact hMorse w (hSub hw)
  · intro v w hv hw he
    rw [hIdx v hv, hIdx w hw]
    exact hOrder v w (hSub hv) (hSub hw)
      (((hGerm v hv).eq_of_nhds).symm.trans_lt (he.trans_eq (hGerm w hw).eq_of_nhds))
  · intro w hw hBand
    have hF := hSub hw
    have hW : w ∈ f ⁻¹' Icc a c := hEqC ▸ (show w ∈ g ⁻¹' Icc a c from hBand)
    have hUp : morseCriticalIndex («I» := Fin 7) f w ≤ 2 := by
      by_contra! he
      exact hW.2.not_gt ((hHigh w hF ⟨hW.1, hW.2.trans hc.2.le⟩).mpr (by omega))
    refine ⟨?_, (hIdx w hw).trans_le hUp⟩
    by_contra! he
    have hIdx0 : morseCriticalIndex («I» := Fin 7) f w = 0 := by rw [← hIdx w hw]; omega
    have hT := (hCut w hF hW).1.mpr (by rw [hIdx0]; decide)
    have hWg : g w ∈ Icc a t := by rw [(hGerm w hw).eq_of_nhds]; exact ⟨hW.1, hT.le⟩
    exact (Nat.not_lt_of_ge ((hOne w hw hWg).symm.le)) he
  · intro w hw hBand
    rw [hIdx w hw]
    have hVal : g w = f w := (hGerm w hw).eq_of_nhds
    exact hUpper w (hVal ▸ hBand) (hSub hw)
  · let i := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
    let i' := L'.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
    let E := Homeomorph.setCongr hEqB
    let F : C(g ⁻¹' Icc a b, f ⁻¹' Icc a b) := ⟨E, E.continuous⟩
    let G : C(f ⁻¹' Icc a b, g ⁻¹' Icc a b) := ⟨E.symm, E.symm.continuous⟩
    have hMark (w : Z) : E (i' w) = i w := Subtype.ext (hL' w)
    intro u v huv
    obtain ⟨j, hj, H⟩ := hDisks (F.comp u) v
      (fun z => (congrArg E (huv z)).trans (hMark (v z)))
    have hInv : G.comp (F.comp u) = u :=
      ContinuousMap.ext fun z => E.symm_apply_apply (u z)
    have hMark' : G.comp (i.comp j) = i'.comp j :=
      ContinuousMap.ext fun z => (congrArg E.symm (hMark (j z)).symm).trans (E.symm_apply_apply (i' (j z)))
    exact ⟨j, hj, hInv ▸ hMark' ▸ H.comp_continuousMap G⟩


/-- The lower normalization band has only indices one
and two and retains its PSC cut and relative topology. -/
theorem exists_normalization_punctured_morse_core_with_minimum_free_psc_cut
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (g : puncturedManifoldOpen p → ℝ) (a b c : ℝ) (hab : a < b),
      c ∈ Ioo a b ∧ ContMDiff J R ∞ g ∧ (∀ l u : ℝ, IsCompact (g ⁻¹' Icc l u)) ∧
      {x | mfderiv J R g x = 0}.Finite ∧ InjOn g {x | mfderiv J R g x = 0} ∧
      (∀ x, mfderiv J R g x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) g x) 0).det) ∧
      (∀ x y, mfderiv J R g x = 0 → mfderiv J R g y = 0 → g x < g y →
        morseCriticalIndex («I» := Fin 7) g x ≤ morseCriticalIndex («I» := Fin 7) g y) ∧
      (∀ x, g x = c → mfderiv J R g x ≠ 0) ∧
      (∀ x, mfderiv J R g x = 0 → g x ∈ Icc a c →
        morseCriticalIndex («I» := Fin 7) g x ∈ Icc (1 : ℕ) 2) ∧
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
  obtain ⟨g, a, b, c, hab, hc, hg, hCompact, hFin, hInj, hMorse, hOrder, hReg, hLow, _, _, _, L, U, D, _, hCollars⟩ :=
    exists_normalization_punctured_morse_core_with_ordered_minimum_free_psc_cut C h₂ hCover p
  exact ⟨g, a, b, c, hab, hc, hg, hCompact, hFin, hInj, hMorse, hOrder, hReg, hLow, L, U, D, hCollars⟩

end

end Uniruledness.AbelianCover
