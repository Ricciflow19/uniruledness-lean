import Uniruledness.AbelianCover.ExactFramedFamilyChangeOfMarks

/-! An auxiliary birth can be made at any marked simply connected
PSC level of a finite proper Morse height. The first surgery is
expressed directly with the original PSC mark as its incoming end. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev K := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  [ChartedSpace (Fin 7 → ℝ) M] [IsManifold K ∞ M]

/-- The proper finite Morse height hypotheses which remain valid
after inserting a local auxiliary pair. -/
structure FiniteProperMorseHeight (f : M → ℝ) : Prop where
  smooth : ContMDiff K R ∞ f
  compactBand : ∀ a b, IsCompact (f ⁻¹' Icc a b)
  finiteCrit : {x | mfderiv K R f x = 0}.Finite
  distinctCrit : InjOn f {x | mfderiv K R f x = 0}
  morse : ∀ x, mfderiv K R f x = 0 →
    IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin 7) f x) 0).det

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Insert an isolated auxiliary birth near the PSC mark and move its
index-two attachment back by the intervening regular-band
diffeomorphism. The new middle mark is PSC and simply connected. -/
theorem exists_auxiliary_psc_circle_surgery_from_mark
    (q₀ : sphere (0 : Euc 5) 1)
    (f : M → ℝ) (hf : FiniteProperMorseHeight f) {c : ℝ}
    (hRegC : ∀ x, f x = c → mfderiv K R f x ≠ 0)
    (A : RegularLevelAtlas (I := Fin 7) f c 6)
    (hPSC : A.HasPositiveScalarCurvature)
    (hSC : SimplyConnectedSpace {x // f x = c}) :
    ∃ (g : M → ℝ) (c' : ℝ) (B : RegularLevelAtlas (I := Fin 7) g c' 6),
      FiniteProperMorseHeight g ∧ (∀ x, g x = c' → mfderiv K R g x ≠ 0) ∧
      B.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {x // g x = c'} ∧
      HasExactFramedCircleFamilyBetweenMarks (ι := Unit) f g c c' A B := by
  obtain ⟨δ, hδ, hWindow⟩ := exists_closed_regular_height_window f hf.finiteCrit c hRegC
  let l := c - δ / 2
  let u := c + δ / 2
  have hlc : l < c := by dsimp [l]; linarith
  have hcu : c < u := by dsimp [u]; linarith
  have hReg (z : M) (hz : f z ∈ Icc l u) : mfderiv K R f z ≠ 0 :=
    hWindow z ⟨by dsimp [l] at hz; linarith [hz.1], by dsimp [u] at hz; linarith [hz.2]⟩
  have hRegL (z : M) (hz : f z = l) : mfderiv K R f z ≠ 0 :=
    hReg z (hz.symm ▸ ⟨le_rfl, hlc.le.trans hcu.le⟩)
  have hRegNeg (z : M) (hz : -f z = -c) : mfderiv K R (-f) z ≠ 0 := by
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr (hRegC z (neg_injective hz))
  obtain ⟨D⟩ := exists_regularLevelAtlas (-f) (-c) 6 (Fintype.card_fin 7) hf.smooth.neg hRegNeg
  have hPD : D.HasPositiveScalarCurvature :=
    A.psc_of_same_level D (fun z => by change f z = c ↔ -f z = -c; rw [neg_inj]) hPSC
  let : SimplyConnectedSpace {x // f x = c} := hSC
  obtain ⟨p⟩ := (inferInstance : Nonempty {x // f x = c})
  obtain ⟨g, Q, x, y, c', B, hg, hCg, _, _, _, _, _, hlx, hxc, hcy, _, _, _, _, _,
    hFinG, hInjG, hMorseG, hOnly, hRc', hEqL, _, hPB, hAux⟩ :=
    exists_marked_auxiliary_birth_surgery_at_psc_cut f hf.smooth hf.compactBand hf.finiteCrit
      hf.distinctCrit hf.morse ⟨hlc, hcu⟩ hReg p.property isOpen_univ (mem_univ _)
      (Fintype.card_fin 7) D hPD
  have hRgL (z : M) (hz : g z = l) : mfderiv K R g z ≠ 0 := by
    intro h
    rcases hOnly z (hz.symm ▸ ⟨le_rfl, hlc.le.trans hcu.le⟩) h with rfl | rfl
    · exact hlx.ne hz.symm
    · exact (hlx.trans (hxc.trans hcy)).ne hz.symm
  obtain ⟨A_l⟩ := exists_regularLevelAtlas f l 6 (Fintype.card_fin 7) hf.smooth hRegL
  obtain ⟨A_g⟩ := exists_regularLevelAtlas g l 6 (Fintype.card_fin 7) hg hRgL
  let W := {z // f z = c}
  let P := {z // f z = l}
  let P' := {z // g z = l}
  let Y := {z // g z = c'}
  let := A.chartedSpace
  let := A_l.chartedSpace
  let := A_g.chartedSpace
  let := B.chartedSpace
  let := A.isManifold
  let := A_l.isManifold
  let := A_g.isManifold
  obtain ⟨F⟩ := exists_regularLevelDiffeomorph_of_compact_critical_free_height_band hf.smooth
    hf.compactBand hf.finiteCrit hlc.le (fun z hz => hReg z ⟨hz.1, hz.2.trans hcu.le⟩) A_l A
  let E := A_l.diffeomorphOfEqualLevel A_g hEqL
  let DW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) levCoordinates
  let DP := diffeomorphToRealLinearChartedSpace (M := P') (n := ∞) levCoordinates
  let := realLinearChartedSpace (M := W) levCoordinates
  let := realLinearChartedSpace (M := P') levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let G := (DW.symm.trans (F.symm.trans E)).trans DP
  let : SimplyConnectedSpace P' := G.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace P' := ChartedSpace.locallyPathConnectedSpace (Euc 6) P'
  obtain ⟨T, a, b, ha, hab, hRad, hDisj, ρ, hρ, hR, hB, hOff, ⟨S⟩, _⟩ := hAux A_g
  have S' : FramedCircleFamilySurgeryCover (fun _ : Unit => T ()) a b
      (circleFamilySurgeryExterior a (fun _ : Unit => hρ ())) Y := by
    convert S using 1
  have hSCY : SimplyConnectedSpace Y :=
    S'.simplyConnected_of_single_circle_surgery (by decide : 2 ≤ 4) q₀ (T ()) ha hab
      (hRad ()) (ρ ()) (hρ ()) (hR ()) (hB () b le_rfl) (hOff ())
  obtain ⟨C, hRad', hDisj', σ, hσ, hR', hB', hOff', hS⟩ :=
    exists_transported_framed_circle_family_with_cutoffs T hRad hDisj ρ hρ hR hB hOff S G
      (Diffeomorph.refl H Y ∞)
  exact ⟨g, c', B, ⟨hg, hCg, hFinG, hInjG, hMorseG⟩, hRc', hPB, hSCY,
    C, a, b, ha, hab, hRad', hDisj', σ, hσ, hR', hB', hOff', hS⟩

end

end Uniruledness.AbelianCover
