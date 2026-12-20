import Uniruledness.AbelianCover.AuxiliarySurgeryFromPSCMark

/-! The same index-one elimination can be applied once again to a
marked circle surgery family obtained by earlier eliminations. -/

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

set_option maxHeartbeats 13000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- If an exact framed surgery family on the current lower mark
already realizes a simply connected PSC mark, an auxiliary birth
there and a specified canceling belt at the preceding lower mark
produce another exact family of the same size at that preceding
mark. Both heights and all marked atlases are permitted to differ. -/
theorem exists_repeated_indexOne_elimination_step
    (hOrient : PositiveJacobianAtlas K M) (q₀ : sphere (0 : Euc 5) 1)
    (f g : M → ℝ) (hComp : ∀ a b, IsCompact (f ⁻¹' Icc a b))
    (hg : FiniteProperMorseHeight g) {s t c : ℝ}
    (hRegC : ∀ x, g x = c → mfderiv K R g x ≠ 0)
    (hPath : PathConnectedSpace {x // f x = t})
    (hSC : SimplyConnectedSpace {x // g x = c})
    (A₀ : RegularLevelAtlas (I := Fin 7) f s 6)
    (A₁ : RegularLevelAtlas (I := Fin 7) f t 6)
    (B : RegularLevelAtlas (I := Fin 7) g c 6)
    (hCancel : HasHomotopicallyCancelingFramedCoreAtMarkedLevel (n := 4) f s t A₀)
    (hPSC : B.HasPositiveScalarCurvature)
    (hFamily : HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g t c A₁ B) :
    ∃ (g' : M → ℝ) (c' : ℝ) (B' : RegularLevelAtlas (I := Fin 7) g' c' 6),
      FiniteProperMorseHeight g' ∧ (∀ x, g' x = c' → mfderiv K R g' x ≠ 0) ∧
      B'.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {x // g' x = c'} ∧
      HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g' s c' A₀ B' := by
  obtain ⟨B₀, hOB₀⟩ := exists_oriented_regularLevelAtlas hOrient g
    (by decide : 0 < 6) (Fintype.card_fin 7) hg.smooth hRegC
  have hPB₀ : B₀.HasPositiveScalarCurvature :=
    B.psc_of_same_level B₀ (fun _ => Iff.rfl) hPSC
  obtain ⟨g', c', B', hg', hRc', hPB', hSC', hAux⟩ :=
    exists_auxiliary_psc_circle_surgery_from_mark q₀ g hg hRegC B₀ hPB₀ hSC
  let P := {x // f x = s}
  let X := {x // f x = t}
  let W := {x // g x = c}
  let Y := {x // g' x = c'}
  let := A₀.chartedSpace
  let := realLinearChartedSpace (M := P) levCoordinates
  obtain ⟨A_t, hOt, T₀, hC⟩ := hCancel
  have hFamily' : HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g t c A_t B₀ :=
    hFamily.change_marks A_t B₀ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let := A_t.chartedSpace
  let := B₀.chartedSpace
  let := B'.chartedSpace
  let := A₀.isManifold
  let := A_t.isManifold
  let := B₀.isManifold
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := W) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace_isManifold (M := P) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := W) (n := ∞) levCoordinates
  let : CompactSpace X := isCompact_iff_compactSpace.mp (by simpa only [Icc_self] using hComp t t)
  let : CompactSpace W := isCompact_iff_compactSpace.mp (by simpa only [Icc_self] using hg.compactBand c c)
  let : PathConnectedSpace X := hPath
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (Euc 6) X
  let : SimplyConnectedSpace W := hSC
  have hOW : PositiveJacobianAtlas H W :=
    positiveJacobianAtlas_realLinearChartedSpace (M := W) hOB₀ levCoordinates
  obtain ⟨T, a, b, ha, hab, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, ⟨S⟩⟩ := hFamily'
  have hNormal := S.normalClosure_cores_eq_top (by decide : 2 ≤ 4) q₀ ha hab hRad hDisj hR
    (fun i => hBelow i b le_rfl) hOff
  obtain ⟨C, r, u, hr, hru, hRad', _, σ, hσ, hR', hB', _, ⟨Saux⟩⟩ := hAux
  have Saux' : FramedCircleFamilySurgeryCover (fun _ : Unit => C ()) r u
      (circleFamilySurgeryExterior r (fun _ : Unit => hσ ())) Y := by
    convert Saux using 1
  have hResult := exists_indexOne_elimination_by_lifted_auxiliary_surgery (by decide : 3 ≤ 4) q₀
    hOt hOW T₀ hC T ha hab hRad hDisj ρ hρ hR hBelow hOff S hNormal
    (C ()) hr hru (hRad' ()) (σ ()) (hσ ()) (hR' ()) (hB' () u le_rfl) Saux'
  exact ⟨g', c', B', hg', hRc', hPB', hSC', hResult⟩

end

end Uniruledness.AbelianCover
