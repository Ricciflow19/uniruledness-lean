import Uniruledness.AbelianCover.NormalizationTracedLevelAndLastBelt
import Uniruledness.AbelianCover.FramedMorseBeltAtRegularLevel
import Uniruledness.AbelianCover.PositiveJacobianInterior
import Uniruledness.AbelianCover.HomotopicMorseBeltCancellation
import Uniruledness.AbelianCover.MarkedIndexTwoBandDescription

/-! Frame the last belt-crossing circle on the oriented
normalization level carrying the traced index-two relations. -/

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

local instance normalizationFramedLevelChartedSpace : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance normalizationFramedLevelIsManifold : IsManifold Zcorn ω Z := normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 9000000 in
/-- On an oriented normalization filling, the last index-one
belt has its actual framed crossing on the same regular level
as all of the traced index-two attaching relations. -/
theorem exists_normalization_core_with_traced_relations_and_framed_last_belt
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier))
    (hOrient : letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
      PositiveJacobianAtlas A C.carrier) :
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
      PathConnectedSpace {x : puncturedManifoldOpen p // f x = t} ∧
      SimplyConnectedSpace {x : puncturedManifoldOpen p // f x = c} ∧
      HasMarkedIndexTwoBandDescription («I» := Fin 7) f t c ∧
      ((∀ x, f x ∈ Ioo a t → mfderiv J R f x ≠ 0) ∨
        ∃ x, f x ∈ Ioo a t ∧ mfderiv J R f x = 0 ∧
          (∀ y, f y ∈ Ioc (f x) t → mfderiv J R f y ≠ 0) ∧
          HasBeltCrossingLoopAtRegularLevel (ι := Fin 7) f x t ∧
          HasFramedMorseBeltAtRegularLevel (ι := Fin 7) f x t 5 ∧
          ∃ s ∈ Ioo a (f x),
            (∀ y, f y ∈ Icc s t → mfderiv J R f y = 0 → y = x) ∧
            ∃ A₀ : RegularLevelAtlas («I» := Fin 7) f s 6,
              HasHomotopicallyCancelingFramedCoreAtMarkedLevel (n := 4) f s t A₀) ∧
      ∀ o : {x // f x = t}, HasTracedNormalRelationsAtRegularLevel (ι := Fin 7) f t b o := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
  let := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
  have hInt : PositiveJacobianAtlas J (manifoldInteriorOpen A (M := C.carrier)) := by
    let := boundarylessInteriorChartedSpace A (M := C.carrier)
    let := boundarylessInterior_isManifold A (M := C.carrier)
    exact positiveJacobianAtlas_realLinearChartedSpace
      (positiveJacobianAtlas_boundarylessInterior A hOrient)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 => ℝ))
  have hOpen := positiveJacobianAtlas_opens hInt (puncturedManifoldOpen p)
  let X := puncturedManifoldOpen p
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin 7 → ℝ) X
  let : SecondCountableTopology (EuclideanHalfSpace 7) := A.secondCountableTopology
  let : SecondCountableTopology C.carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 7) C.carrier
  let : SigmaCompactSpace X := inferInstance
  obtain ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hReg, hLow, hHigh,
    hSCa, hSCb, hPath, L, U, D, hRelations, hNonempty, hLevel, hRc, hIdxTwo, hSCLevel, hPathLevel, hLast, hTrace⟩ :=
    exists_normalization_core_with_traced_level_relations_and_last_belt C h₂ hCover p
  have hMarkedBand := exists_marked_index_two_band_description f hf hComp hFin hInj hMorse
    (Fintype.card_fin 7) htc hReg hRc hIdxTwo
  refine ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hReg, hLow, hHigh,
    hSCa, hSCb, hPath, L, U, D, hRelations, hNonempty, hLevel, hRc, hIdxTwo, hPathLevel t ⟨hat, le_rfl⟩ hReg, hSCLevel, hMarkedBand, ?_, hTrace⟩
  rcases hLast with hNo | ⟨x, hx, hxCrit, hxLast, hBelt⟩
  · exact Or.inl hNo
  · refine Or.inr ⟨x, hx, hxCrit, hxLast, hBelt, ?_, ?_⟩
    · have hLevelComp : IsCompact {x | f x = t} := by
        have he : f ⁻¹' Icc t t = {x | f x = t} := by ext x; simp [Icc_self]
        exact he ▸ hComp t t
      exact exists_framed_morse_belt_at_oriented_regular_level hOpen f (by norm_num) (by simp)
        hf hReg hLevelComp hBelt
    · exact exists_homotopically_canceling_last_index_one (n := 4) (by decide)
        ⟨EuclideanSpace.single (0 : Fin 5) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩ hOpen f hf hComp hFin hInj
        hMorse x hxCrit (hLow x hxCrit ⟨hx.1.le, hx.2.le⟩) hx hxLast
        (fun s hs hRegS => hPathLevel s ⟨hs.1, (hs.2.trans hx.2).le⟩ hRegS)

end

end Uniruledness.AbelianCover
