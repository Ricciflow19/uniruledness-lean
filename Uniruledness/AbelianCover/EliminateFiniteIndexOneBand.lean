import Uniruledness.AbelianCover.RepeatedIndexOneEliminationStep

/-! Eliminate an entire finite band of index-one handles by repeated
auxiliary births at the changing PSC end of an exact circle family. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev K := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {M ι : Type} [Finite ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]
  [TopologicalSpace M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  [ChartedSpace (Fin 7 → ℝ) M] [IsManifold K ∞ M]

omit [DecidableEq ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] [NormalSpace M] in
set_option maxHeartbeats 5000000 in
/-- Move an exact family to the preceding regular level of a compact
band with no critical points. -/
theorem HasExactFramedCircleFamilyBetweenMarks.precompose_regular_band
    {f g : M → ℝ} (hf : FiniteProperMorseHeight f) {a t c : ℝ} (hat : a ≤ t)
    (hReg : ∀ x, f x ∈ Icc a t → mfderiv K R f x ≠ 0)
    (A₀ : RegularLevelAtlas (I := Fin 7) f a 6)
    {A₁ : RegularLevelAtlas (I := Fin 7) f t 6} {B : RegularLevelAtlas (I := Fin 7) g c 6}
    (h : HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g t c A₁ B) :
    HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g a c A₀ B := by
  let P := {x // f x = a}
  let X := {x // f x = t}
  let Y := {x // g x = c}
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  let := B.chartedSpace
  let := A₀.isManifold
  let := A₁.isManifold
  obtain ⟨D⟩ := exists_regularLevelDiffeomorph_of_compact_critical_free_height_band hf.smooth
    hf.compactBand hf.finiteCrit hat hReg A₀ A₁
  let DP := diffeomorphToRealLinearChartedSpace (M := P) (n := ∞) levCoordinates
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) levCoordinates
  let := realLinearChartedSpace (M := P) levCoordinates
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let D' := (DP.symm.trans D).trans DX
  obtain ⟨T, r, s, hr, hrs, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, ⟨S⟩⟩ := h
  obtain ⟨T', hRad', hDisj', σ, hσ, hR', hBelow', hOff', hS'⟩ :=
    exists_transported_framed_circle_family_with_cutoffs T hRad hDisj ρ hρ hR hBelow hOff S
      D' (Diffeomorph.refl H Y ∞)
  exact ⟨T', r, s, hr, hrs, hRad', hDisj', σ, hσ, hR', hBelow', hOff', hS'⟩

set_option maxHeartbeats 13000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Starting from any nonempty exact family of index-two surgeries
at a regular mark above a finite index-one band, remove every
index-one crossing, retaining the number of surgeries and a simply
connected PSC target at each stage. The final family is carried by
the prescribed bottom mark. -/
theorem exists_eliminated_finite_indexOne_band
    (hOrient : PositiveJacobianAtlas K M) (q₀ : sphere (0 : Euc 5) 1)
    (f : M → ℝ) (hf : FiniteProperMorseHeight f) {a t₀ : ℝ} (hat₀ : a ≤ t₀)
    (hRegA : ∀ x, f x = a → mfderiv K R f x ≠ 0)
    (hRegT₀ : ∀ x, f x = t₀ → mfderiv K R f x ≠ 0)
    (hIndex : ∀ x, f x ∈ Icc a t₀ → mfderiv K R f x = 0 →
      morseCriticalIndex (I := Fin 7) f x = 1)
    (hPath : ∀ t ∈ Ioc a t₀, (∀ x, f x = t → mfderiv K R f x ≠ 0) →
      PathConnectedSpace {x // f x = t})
    (A₀ : RegularLevelAtlas (I := Fin 7) f a 6)
    (A_t₀ : RegularLevelAtlas (I := Fin 7) f t₀ 6)
    (g : M → ℝ) (hg : FiniteProperMorseHeight g) {c : ℝ}
    (hRegC : ∀ x, g x = c → mfderiv K R g x ≠ 0)
    (B : RegularLevelAtlas (I := Fin 7) g c 6)
    (hPSC : B.HasPositiveScalarCurvature) (hSC : SimplyConnectedSpace {x // g x = c})
    (hFamily : HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g t₀ c A_t₀ B) :
    ∃ (g' : M → ℝ) (c' : ℝ) (B' : RegularLevelAtlas (I := Fin 7) g' c' 6),
      FiniteProperMorseHeight g' ∧ (∀ x, g' x = c' → mfderiv K R g' x ≠ 0) ∧
      B'.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {x // g' x = c'} ∧
      HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g' a c' A₀ B' := by
  classical
  let C (t : ℝ) := {x : M | f x ∈ Icc a t ∧ mfderiv K R f x = 0}
  have hFinC (t : ℝ) : (C t).Finite := hf.finiteCrit.subset (fun _ hx => hx.2)
  have hInd : ∀ (n : ℕ) (t : ℝ), (C t).ncard = n → a ≤ t → t ≤ t₀ →
      (∀ x, f x = t → mfderiv K R f x ≠ 0) →
      ∀ (A_t : RegularLevelAtlas (I := Fin 7) f t 6)
        (v : M → ℝ), FiniteProperMorseHeight v →
      ∀ (d : ℝ), (∀ x, v x = d → mfderiv K R v x ≠ 0) →
      ∀ (D : RegularLevelAtlas (I := Fin 7) v d 6), D.HasPositiveScalarCurvature →
        SimplyConnectedSpace {x // v x = d} →
        HasExactFramedCircleFamilyBetweenMarks (ι := ι) f v t d A_t D →
      ∃ (w : M → ℝ) (e : ℝ) (E : RegularLevelAtlas (I := Fin 7) w e 6),
        FiniteProperMorseHeight w ∧ (∀ x, w x = e → mfderiv K R w x ≠ 0) ∧
        E.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {x // w x = e} ∧
        HasExactFramedCircleFamilyBetweenMarks (ι := ι) f w a e A₀ E := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hn hat htt₀ hRegT A_t v hv d hRegD D hPD hSCD hF
      by_cases hEmpty : C t = ∅
      · have hReg (x : M) (hx : f x ∈ Icc a t) : mfderiv K R f x ≠ 0 := by
          intro hc
          exact (notMem_empty x) (hEmpty ▸ (show x ∈ C t from ⟨hx, hc⟩))
        exact ⟨v, d, D, hv, hRegD, hPD, hSCD, hF.precompose_regular_band hf hat hReg A₀⟩
      have hNonempty : (C t).Nonempty := nonempty_iff_ne_empty.mpr hEmpty
      have hImage : (f '' C t).Finite := (hFinC t).image f
      let V := hImage.toFinset
      have hV : V.Nonempty := by
        obtain ⟨x, hx⟩ := hNonempty
        exact ⟨f x, hImage.mem_toFinset.mpr (mem_image_of_mem f hx)⟩
      obtain ⟨x, hx, hMax⟩ := hImage.mem_toFinset.mp (Finset.max'_mem V hV)
      have hxVal : f x ∈ Ioo a t :=
        ⟨hx.1.1.lt_of_ne (fun he => hRegA x he.symm hx.2),
          hx.1.2.lt_of_ne (fun he => hRegT x he hx.2)⟩
      have hClear (y : M) (hy : f y ∈ Ioc (f x) t) : mfderiv K R f y ≠ 0 := by
        intro hc
        have hyC : y ∈ C t := ⟨⟨hxVal.1.le.trans hy.1.le, hy.2⟩, hc⟩
        have hBound : f y ≤ V.max' hV := Finset.le_max' V (f y)
          (hImage.mem_toFinset.mpr (mem_image_of_mem f hyC))
        exact hy.1.not_ge (hBound.trans_eq hMax.symm)
      obtain ⟨s, hs, hOnly, A_s, hCancel⟩ :=
        exists_homotopically_canceling_last_index_one (n := 4) (by decide) q₀ hOrient f
          hf.smooth hf.compactBand hf.finiteCrit hf.distinctCrit hf.morse x hx.2
          (hIndex x ⟨hx.1.1, hx.1.2.trans htt₀⟩ hx.2) hxVal hClear
          (fun r hr hRegR => hPath r ⟨hr.1, hr.2.le.trans (hxVal.2.le.trans htt₀)⟩ hRegR)
      have hst : s < t := hs.2.trans hxVal.2
      have hRegS (y : M) (hy : f y = s) : mfderiv K R f y ≠ 0 := by
        intro hc
        obtain rfl := hOnly y (hy.symm ▸ ⟨le_rfl, hst.le⟩) hc
        exact hs.2.ne hy.symm
      have hSub : C s ⊆ C t := fun _ hy => ⟨⟨hy.1.1, hy.1.2.trans hst.le⟩, hy.2⟩
      have hStrict : C s ⊂ C t := by
        apply (Set.ssubset_iff_of_subset hSub).mpr
        exact ⟨x, hx, fun hy => hs.2.not_ge (show f x ≤ s from hy.1.2)⟩
      have hLt : (C s).ncard < n := (Set.ncard_lt_ncard hStrict (hFinC t)).trans_eq hn
      obtain ⟨w, e, E, hw, hRegE, hPE, hSCE, hE⟩ :=
        exists_repeated_indexOne_elimination_step hOrient q₀ f v hf.compactBand hv hRegD
          (hPath t ⟨hxVal.1.trans hxVal.2, htt₀⟩ hRegT) hSCD A_s A_t D hCancel hPD hF
      exact ih (C s).ncard hLt s rfl hs.1.le (hst.le.trans htt₀) hRegS A_s w hw e hRegE E hPE hSCE hE
  exact hInd (C t₀).ncard t₀ rfl hat₀ le_rfl hRegT₀ A_t₀ g hg c hRegC B hPSC hSC hFamily

end

end Uniruledness.AbelianCover
