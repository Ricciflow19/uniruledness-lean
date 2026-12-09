import Uniruledness.AppendixA.CocycleSections
import Uniruledness.AppendixA.FrameSectionCoordinates
import Uniruledness.AppendixA.ModuleCoverSections
import Uniruledness.AppendixA.ToricLineBundles

/-!
# Global sections and the toric cocycle

The coordinates of a geometric section on the maximal charts satisfy
the cocycle equations and determine the section. This transfers the
vanishing for the class `3L` to geometric line bundles.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u
variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

/-- The coordinate of a geometric section in the frame of a maximal chart. -/
noncomputable def maximalChartSectionCoordinate {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤)) (i : MaximalChart) : ChartRing R (chartFacets i) :=
  specSectionCoordinate (frames i) (restrictSection (maximalChartInclusion R i) M x)

@[simp] theorem maximalChartSectionCoordinate_zero {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i : MaximalChart) :
    maximalChartSectionCoordinate R frames (0 : Γ(M, ⊤)) i = 0 := by
  simp only [maximalChartSectionCoordinate, restrictSection, map_zero]
  exact specSectionCoordinate_zero (frames i)

set_option backward.isDefEq.respectTransparency false in
private theorem maximalChartSectionCoordinate_face {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤)) (i : MaximalChart) (s : FanFace)
    (hs : s.val ⊆ chartFacets i) :
    specSectionCoordinate (restrictChartFrame R frames i s hs) (restrictSection (toricFaceInclusion R s) M x) =
      restrictChartRing R hs (maximalChartSectionCoordinate R frames x i) := by
  let f := faceMap R hs
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hs
  let h : f ≫ g = k := faceMap_comp_maximalChartInclusion R s i hs
  change specSectionCoordinate (restrictFrame f (frames i))
    ((restrictionFactorization f g k h M).hom.app ⊤ (restrictSection k M x)) = _
  rw [restrictSection_factorization]
  exact @specSectionCoordinate_restrict _ _ (CommRingCat.ofHom (restrictChartRing R hs).toRingHom)
    (faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hs) _ (frames i)
      (restrictSection g M x)

/-- The compatible chart sections induced by a geometric section. -/
noncomputable def globalSectionToCocycleSection {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤)) : (maximalChartFramesCocycle R frames).Section where
  onChart := maximalChartSectionCoordinate R frames x
  compatible i j := by
    let s := overlapFace i j
    rw [maximalChartFramesCocycle_unit_eq_changeFrame,
      ← maximalChartSectionCoordinate_face R frames x i s Finset.inter_subset_left,
      ← maximalChartSectionCoordinate_face R frames x j s Finset.inter_subset_right]
    exact (specSectionCoordinate_changeFrame (restrictChartFrame R frames j s Finset.inter_subset_right)
      (restrictChartFrame R frames i s Finset.inter_subset_left) (restrictSection (toricFaceInclusion R s) M x)).symm

set_option backward.isDefEq.respectTransparency false in
theorem globalSection_eq_of_maximalChartCoordinates {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x y : Γ(M, ⊤))
    (h : ∀ i, maximalChartSectionCoordinate R frames x i = maximalChartSectionCoordinate R frames y i) : x = y := by
  let C := maximalChartCover R
  let U (i : MaximalChart) := (maximalChartInclusion R i) ''ᵁ (⊤ : (C.X i).Opens)
  have hU : iSup U = ⊤ := by
    simp only [U, Scheme.Hom.image_top_eq_opensRange]
    exact C.iSup_opensRange
  apply (globalSectionsEquivCover M U hU).injective
  apply Subtype.ext
  funext i
  have hi := h i
  have hr : restrictSection (maximalChartInclusion R i) M x =
      restrictSection (maximalChartInclusion R i) M y := by
    have h₁ := (ConcreteCategory.bijective_of_isIso ((frames i).hom.app ⊤)).injective
    have h₂ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R (chartFacets i)))).hom).injective
    exact h₁ (h₂ hi)
  change restrictGlobalSection M U x i = restrictGlobalSection M U y i
  exact hr

theorem maximalChartFramesCocycle_hasNonzeroSection_of_globalSection [IsDomain R] {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (x : Γ(M, ⊤)) (hx : x ≠ 0) :
    (maximalChartFramesCocycle R frames).HasNonzeroSection := by
  refine ⟨globalSectionToCocycleSection R frames x, ?_⟩
  by_contra! h
  apply hx
  apply globalSection_eq_of_maximalChartCoordinates R frames
  intro i
  exact (h i).trans (maximalChartSectionCoordinate_zero R frames i).symm

theorem lineBundleCoordinates_effective_of_nonzero_section (K : Type u) [Field K]
    (M : (toricScheme K).Modules) [M.IsQuasicoherent] (h : HasLocalFrames M)
    (x : Γ(M, ⊤)) (hx : x ≠ 0) :
    0 ≤ (effectiveCoordinates (lineBundleCoordinates K M h)).x ∧
      0 ≤ (effectiveCoordinates (lineBundleCoordinates K M h)).y ∧
      0 ≤ (effectiveCoordinates (lineBundleCoordinates K M h)).z := by
  let frames := maximalChartFramesOfLocalFrames K M h
  exact (maximalChartFramesCocycle K frames).hasNonzeroSection_iff_effectiveCoordinates.mp
    (maximalChartFramesCocycle_hasNonzeroSection_of_globalSection K frames x hx)

/-- A line bundle with the Cartier coordinates of `3L` has no nonzero global sections. -/
theorem lineBundleCoordinates_threeL_globalSection_eq_zero (K : Type u) [Field K]
    (M : (toricScheme K).Modules) [M.IsQuasicoherent] (h : HasLocalFrames M)
    (hL : lineBundleCoordinates K M h = threeL) (x : Γ(M, ⊤)) : x = 0 := by
  by_contra hx
  have he := lineBundleCoordinates_effective_of_nonzero_section K M h x hx
  simp [hL, threeL_effectiveCoordinates] at he

end Uniruledness.AppendixA
