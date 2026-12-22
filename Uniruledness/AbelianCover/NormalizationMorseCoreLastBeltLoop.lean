import Uniruledness.AbelianCover.NormalizationMorseCoreNormalGenerators
import Uniruledness.AbelianCover.BeltCrossingLoopAtRegularLevel

/-! The last index-one handle has a belt-crossing loop
on the same regular level that carries the normal relations. -/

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

local instance normalizationLastBeltChartedSpace : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance normalizationLastBeltIsManifold : IsManifold Zcorn ω Z := normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 14000000 in
/-- If the normalization core has any index-one handles,
carry the last one's belt and crossing loop to the regular
level with the algebraic handle relations. -/
theorem exists_normalization_morse_core_with_last_belt_crossing_loop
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
          HasBeltCrossingLoopAtRegularLevel (ι := Fin 7) f x t) := by
  classical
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
  obtain ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hReg, hLow, hHigh,
    hSCa, hSCb, hPath, L, U, D, hRelations, hNonempty, hLevel, hRc, hIdxTwo, hSCLevel, hPathLevel, hBelts⟩ :=
    exists_normalization_morse_core_with_belt_crossing_loops C h₂ hCover p
  refine ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hReg, hLow, hHigh,
    hSCa, hSCb, hPath, L, U, D, hRelations, hNonempty, hLevel, hRc, hIdxTwo, hSCLevel, hPathLevel, ?_⟩
  let C₁ := {x : X | f x ∈ Ioo a t ∧ mfderiv J R f x = 0}
  by_cases hEmpty : C₁ = ∅
  · exact Or.inl fun x hx hCrit => (show x ∉ C₁ by rw [hEmpty]; exact notMem_empty _)
      ⟨hx, hCrit⟩
  · have hC : C₁.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
    have hSub : C₁ ⊆ {x : X | mfderiv J R f x = 0} := fun _ hx => hx.2
    have hH : (f '' C₁).Finite := (hFin.subset hSub).image f
    let S₁ := hH.toFinset
    have hS : S₁.Nonempty := by
      obtain ⟨x, hx⟩ := hC
      exact ⟨f x, hH.mem_toFinset.mpr (mem_image_of_mem f hx)⟩
    have hMax : S₁.max' hS ∈ f '' C₁ := hH.mem_toFinset.mp (Finset.max'_mem S₁ hS)
    obtain ⟨x, hx, he⟩ := hMax
    have hClear (y : X) (hy : f y ∈ Ioc (f x) t) (hCrit : mfderiv J R f y = 0) : False := by
      have hUpper : f y < t := hy.2.lt_of_ne fun h => hReg y h hCrit
      have hyC : y ∈ C₁ := ⟨⟨hx.1.1.trans hy.1, hUpper⟩, hCrit⟩
      have hBound : f y ≤ S₁.max' hS := Finset.le_max' S₁ (f y)
        (hH.mem_toFinset.mpr (mem_image_of_mem f hyC))
      exact hy.1.not_ge (hBound.trans_eq he.symm)
    refine Or.inr ⟨x, hx.1, hx.2, hClear, ?_⟩
    exact exists_belt_crossing_loop_at_later_regular_level f hf hComp hFin (hBelts x hx.1 hx.2) hClear

end

end Uniruledness.AbelianCover
