import Uniruledness.AbelianCover.EliminateIndexOneBandBeforePSCCut
import Uniruledness.AbelianCover.NormalizationMorseCoreNormalGenerators
import Uniruledness.AbelianCover.PositiveJacobianInterior

/-! On the oriented normalization filling, remove the entire
index-one band and carry the remaining index-two surgeries directly
on the marked incoming normalization level. -/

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

local instance normalizationEliminationChartedSpace : ChartedSpace Zmodel Z :=
  normalizationComplexAnalyticChartedSpace
local instance normalizationEliminationIsManifold : IsManifold Zcorn ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Given the oriented two-connected normalization filling, there is
an exact finite framed circle family on its original incoming mark
whose simultaneous surgery result is a simply connected PSC mark.
All the original index-one crossings have been eliminated from
this marked surgery description. -/
theorem exists_normalization_marked_family_without_indexOne_handles
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier))
    (hOrient : letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
      PositiveJacobianAtlas A C.carrier) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (f g : puncturedManifoldOpen p → ℝ) (a b t c c' : ℝ)
      (A₀ : RegularLevelAtlas («I» := Fin 7) f a 6)
      (D : RegularLevelAtlas («I» := Fin 7) g c' 6) (k : ℕ),
      a < t ∧ t < c ∧ c < b ∧ FiniteProperMorseHeight f ∧ FiniteProperMorseHeight g ∧
      (∀ x, f x = a → mfderiv J R f x ≠ 0) ∧
      (∀ x, g x = c' → mfderiv J R g x ≠ 0) ∧
      Nonempty (HeightProductCollar J Zcorn (P := Z) f a) ∧
      Nonempty (HeightProductCollar J (𝓡 6) (P := S) f b) ∧
      D.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {x // g x = c'} ∧
      HasExactFramedCircleFamilyBetweenMarks (ι := Fin (k + 1)) f g a c' A₀ D ∧
      ((k = 0 ∧ ∀ x, f x ∈ Icc t c → mfderiv J R f x ≠ 0) ∨
        ∃ q : Fin (k + 1) → puncturedManifoldOpen p, Injective q ∧
          range q = {x | f x ∈ Icc t c ∧ mfderiv J R f x = 0}) := by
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
  obtain ⟨f, a, b, t, c, hat, htc, hcb, hf, hComp, hFin, hInj, hMorse, hRegT, hLow, _,
    _, _, _, ⟨L⟩, U, ⟨D, hPSC⟩, _, _, _, hRegC, hIndexTwo, hSC, hPath, _⟩ :=
    exists_normalization_morse_core_with_belt_crossing_loops C h₂ hCover p
  have hRegA (x : X) (hx : f x = a) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf L.region L.interval L.identify L.height_eq
      ⟨x, L.covers_level x hx⟩
  have hF : FiniteProperMorseHeight f := ⟨hf, hComp, hFin, hInj, hMorse⟩
  obtain ⟨A₀⟩ := exists_regularLevelAtlas f a 6 (Fintype.card_fin 7) hf hRegA
  obtain ⟨g, c', E, k, hg, hRc', hPE, hSCE, hFamily, hCount⟩ :=
    exists_eliminated_indexOne_band_before_psc_cut hOpen
      ⟨EuclideanSpace.single (0 : Fin 5) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
      f hF hat.le htc hRegA hRegT hRegC (fun x hx h => hLow x h hx) hIndexTwo hPath hSC A₀ D hPSC
  exact ⟨f, g, a, b, t, c, c', A₀, E, k, hat, htc, hcb, hF, hg, hRegA, hRc', ⟨L⟩, U,
    hPE, hSCE, hFamily, hCount⟩

end

end Uniruledness.AbelianCover
