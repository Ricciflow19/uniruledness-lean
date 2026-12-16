import Uniruledness.AbelianCover.NormalizationPuncturedInteriorTwoConnected
import Uniruledness.AbelianCover.NormalizationPuncturedFillingMorseHeight
import Uniruledness.AbelianCover.TwoEndedCylindricalCoreRetraction
import Uniruledness.AbelianCover.TwoEndedIndexOrderedMorseHeight
import Uniruledness.AbelianCover.HeightProductCollarLevelSection
import Uniruledness.AbelianCover.RelativeCubeHomotopicMarking

/-! The actual compact Morse band from the incoming normalization
to a round sphere retains the relative topology obtained by surgery. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval Topology Topology.Homotopy

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev Zcorn := 𝓘(ℝ, Zmodel)
private abbrev z₀ := normalizationExceptionalWallSphere OnePoint.infty
private abbrev S := sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

local instance normalizationPuncturedMorseCoreCharts : ChartedSpace Zmodel Z :=
  normalizationComplexAnalyticChartedSpace

local instance normalizationPuncturedMorseCoreIsManifold : IsManifold Zcorn ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 12000000 in
/-- The normalization-to-sphere Morse band is simply connected,
retains the incoming fixed-boundary disk property, and has its
critical values ordered by index. -/
theorem exists_normalization_punctured_index_ordered_morse_core_with_full_lower_collar
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a b : ℝ) (hab : a < b),
      ContMDiff J R ∞ f ∧ (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
      (∀ x, mfderiv J R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) f x) 0).det) ∧
      (∀ x y, mfderiv J R f x = 0 → mfderiv J R f y = 0 → f x < f y →
        morseCriticalIndex («I» := Fin 7) f x ≤ morseCriticalIndex («I» := Fin 7) f y) ∧
      ∃ (L : HeightProductCollar J Zcorn (P := Z) f a)
        (_ : HeightProductCollar J (𝓡 6) (P := S) f b),
      L.CoversLowerSublevel ∧
      let K := f ⁻¹' Icc a b
      let i := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
      SimplyConnectedSpace K ∧
      ∀ (u : C(I^(Fin 2), K)) (v : C(Cube.boundary (Fin 2), Z)),
        (∀ z : Cube.boundary (Fin 2), u z.val = i (v z)) →
        ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = v z) ∧
          u.HomotopicRel (i.comp g) (Cube.boundary (Fin 2)) := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
  let := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
  let X := puncturedManifoldOpen p
  let Y := puncturedManifoldOpen p.val
  let : SecondCountableTopology (EuclideanHalfSpace (6 + 1)) := (𝓡∂ (6 + 1)).secondCountableTopology
  let : SecondCountableTopology C.carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace (6 + 1)) C.carrier
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin (6 + 1) → ℝ) X
  let : SigmaCompactSpace X := inferInstance
  let : MetrizableSpace X := Manifold.metrizableSpace (𝓘(ℝ, Fin (6 + 1) → ℝ)) X
  let A' := C.toCollaredNormalizationManifold.smoothIncomingCollar
  have hA' : (𝓡∂ (6 + 1)).boundary C.carrier ⊆ range A'.zeroSection := hCover
  obtain ⟨C₀, C₁, hDisj, hCompact, hMark⟩ :=
    exists_marked_cylindrical_ends_of_punctured_smooth_filling (d := 6) A' hA' p
  obtain ⟨hSC, E, hInv, hSurj⟩ := exists_normalization_punctured_interior_twoConnected_marking C h₂ p
  let : SimplyConnectedSpace X := hSC
  obtain ⟨f, a, b, hf, hab, hCompactBands, ha, hb, L, U, hL, hBand, hLower, _, hFinite, hDistinct, hMorse, hOrder⟩ :=
    exists_proper_twoEnded_index_ordered_morse_height_with_full_lower_collar C₀ C₁ hDisj hCompact
  let K := f ⁻¹' Icc a b
  let P (T : Set X) : Prop := ∃ Q : ContinuousMap.HomotopyEquiv X T,
    Q.invFun = ContinuousMap.subtypeVal T ∧ ∀ y : T, Q y.val = y
  have hP : P K := by
    change P (f ⁻¹' Icc a b)
    rw [hBand]
    exact exists_cylindrical_core_homotopyEquiv C₀ C₁ hDisj ha hb
  obtain ⟨Q, _, hQ⟩ := hP
  let i₀ : C(Z, Y) := C.incomingInPuncture p
  let i : C(Z, K) := L.levelSectionInBand ⟨le_rfl, hab.le⟩
  let j : C(K, X) := ContinuousMap.subtypeVal K
  let k := j.comp i
  let pt : Ioi (0 : ℝ) := ⟨-a, ha⟩
  obtain ⟨G, hStart, hEnd⟩ := hMark pt
  let G₁ : C(↥unitInterval × Z, X) := E.toFun.comp G
  have hStart' (z : Z) : G₁ (0, z) = (E.toFun.comp i₀) z := by
    apply congrArg E.toFun
    exact Subtype.ext (hStart z)
  have hEnd' (z : Z) : G₁ (1, z) = (E.toFun.comp (E.invFun.comp k)) z := by
    apply congrArg E.toFun
    apply Subtype.ext
    change (G (1, z)).val = (E.invFun (k z)).val
    rw [hEnd z, hInv]
    exact congrArg (fun x : X => x.val.val) (hLower z).symm
  let H₀ : (E.toFun.comp i₀).Homotopy (E.toFun.comp (E.invFun.comp k)) := ⟨G₁, hStart', hEnd'⟩
  obtain ⟨H₁⟩ := E.right_inv
  let H₁' : (E.toFun.comp (E.invFun.comp k)).Homotopy k := H₁.comp (ContinuousMap.Homotopy.refl k)
  let H := H₀.trans H₁'
  have hPush (u : C(I^(Fin 2), X)) (v : C(Cube.boundary (Fin 2), Z))
      (hv : ∀ z : Cube.boundary (Fin 2), u z.val = (E.toFun.comp i₀) (v z)) :
      ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = v z) ∧
        u.HomotopicRel ((E.toFun.comp i₀).comp g) (Cube.boundary (Fin 2)) := by
    let : SimplyConnectedSpace Z := normalizationComplexPoints_simplyConnected
    obtain ⟨F⟩ := squareBoundary_homotopic_const_of_simplyConnected v z₀
    exact exists_cube_homotopicRel_into_image_of_homotopyGroup_surjective
      (E.toFun.comp i₀) z₀ hSurj u v hv F
  refine ⟨f, a, b, hab, hf, hCompactBands, hFinite, hDistinct, hMorse, hOrder, L, U, hL,
    Q.simplyConnectedSpace_iff.mp hSC, ?_⟩
  intro u v hv
  obtain ⟨g, hg, HH⟩ := cube_homotopicRel_into_image_of_homotopic_marking H hPush (j.comp u) v
    (fun z => congrArg j (hv z))
  have h₀ : Q.toFun.comp (j.comp u) = u := ContinuousMap.ext (fun z => hQ (u z))
  have h₁ : Q.toFun.comp (k.comp g) = i.comp g := ContinuousMap.ext (fun z => hQ (i (g z)))
  exact ⟨g, hg, h₀ ▸ h₁ ▸ HH.comp_continuousMap Q.toFun⟩

/-- The marked normalization-to-sphere Morse core retains
its relative disk property and has index-ordered heights. -/
theorem exists_normalization_punctured_index_ordered_morse_core_with_fixedBoundary_disks
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a b : ℝ) (hab : a < b),
      ContMDiff J R ∞ f ∧ (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
      (∀ x, mfderiv J R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) f x) 0).det) ∧
      (∀ x y, mfderiv J R f x = 0 → mfderiv J R f y = 0 → f x < f y →
        morseCriticalIndex («I» := Fin 7) f x ≤ morseCriticalIndex («I» := Fin 7) f y) ∧
      ∃ (L : HeightProductCollar J Zcorn (P := Z) f a)
        (_ : HeightProductCollar J (𝓡 6) (P := S) f b),
      let K := f ⁻¹' Icc a b
      let i := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
      SimplyConnectedSpace K ∧
      ∀ (u : C(I^(Fin 2), K)) (v : C(Cube.boundary (Fin 2), Z)),
        (∀ z : Cube.boundary (Fin 2), u z.val = i (v z)) →
        ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = v z) ∧
          u.HomotopicRel (i.comp g) (Cube.boundary (Fin 2)) := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
  let := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
  obtain ⟨f, a, b, hab, hf, hCompact, hFin, hDistinct, hMorse, hOrder, L, U, _, hCore⟩ :=
    exists_normalization_punctured_index_ordered_morse_core_with_full_lower_collar C h₂ hCover p
  exact ⟨f, a, b, hab, hf, hCompact, hFin, hDistinct, hMorse, hOrder, L, U, hCore⟩

/-- The compact band between the actual normalization and sphere
Morse levels is simply connected. The incoming level marking
retains the fixed-boundary disk homotopy property. -/
theorem exists_normalization_punctured_morse_core_with_fixedBoundary_disks
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a b : ℝ) (hab : a < b),
      ContMDiff J R ∞ f ∧ (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
      (∀ x, mfderiv J R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) f x) 0).det) ∧
      ∃ (L : HeightProductCollar J Zcorn (P := Z) f a)
        (_ : HeightProductCollar J (𝓡 6) (P := S) f b),
      let K := f ⁻¹' Icc a b
      let i := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
      SimplyConnectedSpace K ∧
      ∀ (u : C(I^(Fin 2), K)) (v : C(Cube.boundary (Fin 2), Z)),
        (∀ z : Cube.boundary (Fin 2), u z.val = i (v z)) →
        ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = v z) ∧
          u.HomotopicRel (i.comp g) (Cube.boundary (Fin 2)) := by
  dsimp only
  obtain ⟨f, a, b, hab, hf, hCompact, hFin, hDistinct, hMorse, _, hCore⟩ :=
    exists_normalization_punctured_index_ordered_morse_core_with_fixedBoundary_disks C h₂ hCover p
  exact ⟨f, a, b, hab, hf, hCompact, hFin, hDistinct, hMorse, hCore⟩

end

end Uniruledness.AbelianCover
