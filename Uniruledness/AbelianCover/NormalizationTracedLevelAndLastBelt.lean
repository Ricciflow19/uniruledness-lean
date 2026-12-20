import Uniruledness.AbelianCover.NormalizationMorseCoreLastBeltLoop
import Uniruledness.AbelianCover.TracedRegularLevelRelations

/-! At the common regular level, trace the algebraic
relations and retain the last handle's belt-crossing circle. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval Topology.Homotopy

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev Zcorn := 𝓘(ℝ, Zmodel)
private abbrev S := sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

local instance normalizationTracedChartedSpace : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance normalizationTracedIsManifold : IsManifold Zcorn ω Z := normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 14000000 in
/-- In the normalization core, the last index-one belt
and the traced index-two relations occur on the same
regular level. -/
theorem exists_normalization_core_with_traced_level_relations_and_last_belt
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a b t c : ℝ),
      a < t ∧ t < c ∧ c < b ∧ ContMDiff J R ∞ f ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
      (∀ x, mfderiv J R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) f x) 0).det) ∧
      (∀ x, f x = t → mfderiv J R f x ≠ 0) ∧
      (∀ x, mfderiv J R f x = 0 → f x ∈ Icc a t → morseCriticalIndex («I» := Fin 7) f x = 1) ∧
      (∀ x, mfderiv J R f x = 0 → f x ∈ Icc t b → 2 ≤ morseCriticalIndex («I» := Fin 7) f x) ∧
      SimplyConnectedSpace (f ⁻¹' Iic a) ∧ SimplyConnectedSpace (f ⁻¹' Iic b) ∧
      PathConnectedSpace (f ⁻¹' Iic t) ∧
      Nonempty (HeightProductCollar J Zcorn (P := Z) f a) ∧
      Nonempty (HeightProductCollar J (𝓡 6) (P := S) f b) ∧
      (∃ D : RegularLevelAtlas («I» := Fin 7) (-f) (-c) 6, D.HasPositiveScalarCurvature) ∧
      (∀ o : f ⁻¹' Iic t, ∃ W : Set (FundamentalGroup (f ⁻¹' Iic t) o), W.Finite ∧
        W.ncard ≤ {x | f x ∈ Icc t b ∧ mfderiv J R f x = 0 ∧
          morseCriticalIndex («I» := Fin 7) f x = 2}.ncard ∧
        Subgroup.normalClosure W = ⊤ ∧
        ∀ w : FundamentalGroup (f ⁻¹' Iic t) o, Relation.ReflTransGen (RelatorSlide W) 1 w) ∧
      Nonempty {x // f x = t} ∧
      (∀ o : {x // f x = t}, Bijective (FundamentalGroup.map (heightLevelSublevelInclusion f t) o) ∧
        ∃ W : Set (FundamentalGroup {x // f x = t} o), W.Finite ∧
          W.ncard ≤ {x | f x ∈ Icc t b ∧ mfderiv J R f x = 0 ∧
            morseCriticalIndex («I» := Fin 7) f x = 2}.ncard ∧
          Subgroup.normalClosure W = ⊤ ∧
          ∀ w : FundamentalGroup {x // f x = t} o, Relation.ReflTransGen (RelatorSlide W) 1 w) ∧
      (∀ x, f x = c → mfderiv J R f x ≠ 0) ∧
      (∀ x, f x ∈ Icc t c → mfderiv J R f x = 0 → morseCriticalIndex («I» := Fin 7) f x = 2) ∧
      SimplyConnectedSpace {x : puncturedManifoldOpen p // f x = c} ∧
      (∀ s ∈ Ioc a t, (∀ x, f x = s → mfderiv J R f x ≠ 0) →
        PathConnectedSpace {x : puncturedManifoldOpen p // f x = s}) ∧
      ((∀ x, f x ∈ Ioo a t → mfderiv J R f x ≠ 0) ∨
        ∃ x, f x ∈ Ioo a t ∧ mfderiv J R f x = 0 ∧
          (∀ y, f y ∈ Ioc (f x) t → mfderiv J R f y ≠ 0) ∧
          HasBeltCrossingLoopAtRegularLevel (ι := Fin 7) f x t) ∧
      ∀ o : {x // f x = t}, HasTracedNormalRelationsAtRegularLevel (ι := Fin 7) f t b o := by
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
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (Fin (6 + 1) → ℝ) X
  obtain ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hReg, hLow, hHigh,
    hSCa, hSCb, hPath, L, U, D, hRelations, hNonempty, hLevel, hRc, hIdxTwo, hSCLevel, hPathLevel, hLast⟩ :=
    exists_normalization_morse_core_with_last_belt_crossing_loop C h₂ hCover p
  refine ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hReg, hLow, hHigh,
    hSCa, hSCb, hPath, L, U, D, hRelations, hNonempty, hLevel, hRc, hIdxTwo, hSCLevel, hPathLevel, hLast, fun o => ?_⟩
  obtain ⟨U'⟩ := U
  have hRb (x : X) (hx : f x = b) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf U'.region U'.interval U'.identify U'.height_eq
      ⟨x, U'.covers_level x hx⟩
  exact exists_traced_normal_relations_at_regular_level f hf hComp hFin hInj hMorse (Fintype.card_fin 7)
    (htc.trans hcb) hReg hRb (fun x hx hp => hHigh x hp hx)
    (isPathConnected_iff_pathConnectedSpace.mpr hPath) hSCb o (hLevel o).1

end

end Uniruledness.AbelianCover
