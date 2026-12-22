import Uniruledness.AppendixA.ToricGeometricSections

/-!
# Gluing compatible toric chart sections

A family of chart coefficients satisfying the transition equations gives
a unique global section of the original module.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

private noncomputable abbrev chartOpen (i : MaximalChart) : (toricScheme R).Opens :=
  (maximalChartInclusion R i) ''ᵁ (⊤ : (faceScheme R (chartFacets i)).Opens)

private noncomputable abbrev faceOpen (s : FanFace) : (toricScheme R).Opens :=
  (toricFaceInclusion R s) ''ᵁ (⊤ : (faceScheme R s.val).Opens)

private theorem faceOpen_le_chartOpen (s : FanFace) (i : MaximalChart) (hi : s.val ⊆ chartFacets i) :
    faceOpen R s ≤ chartOpen R i := by
  let _ : IsOpenImmersion (faceMap R hi) := faceMap_isOpenImmersion R
    (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  have he : (maximalChartInclusion R i) ''ᵁ (faceMap R hi ''ᵁ ⊤) = faceOpen R s := by
    simp only [faceOpen, Scheme.Hom.image_top_eq_opensRange, ← Scheme.Hom.opensRange_comp,
      faceMap_comp_maximalChartInclusion R s i hi]
  exact he ▸ (maximalChartInclusion R i).image_mono le_top

private theorem commonFace_open_eq_inf (i j : MaximalChart) :
    faceOpen R (overlapFace i j) = chartOpen R i ⊓ chartOpen R j := by
  apply le_antisymm
  · exact le_inf (faceOpen_le_chartOpen R _ _ Finset.inter_subset_left)
      (faceOpen_le_chartOpen R _ _ Finset.inter_subset_right)
  · simp only [faceOpen, chartOpen, Scheme.Hom.image_top_eq_opensRange]
    rintro x ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨w, hw, _⟩ := (maximalChartInclusion_eq_iff R y z).mp hz.symm
    refine ⟨w, ?_⟩
    rw [← faceMap_comp_maximalChartInclusion R (overlapFace i j) i Finset.inter_subset_left,
      Scheme.Hom.comp_apply, hw]

set_option backward.isDefEq.respectTransparency false in
private theorem faceCoordinate_of_chartSection {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    (x : Γ(M, chartOpen R i)) :
    specSectionCoordinate (restrictChartFrame R frames i s hi)
      (M.presheaf.map (homOfLE (faceOpen_le_chartOpen R s i hi)).op x) =
      restrictChartRing R hi (specSectionCoordinate (frames i) x) := by
  let f := faceMap R hi
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  let h : f ≫ g = k := faceMap_comp_maximalChartInclusion R s i hi
  have hImage : g ''ᵁ (f ''ᵁ (⊤ : (faceScheme R s.val).Opens)) = k ''ᵁ ⊤ := by
    simp only [Scheme.Hom.image_top_eq_opensRange, ← Scheme.Hom.opensRange_comp]
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun p : faceScheme R s.val ⟶ toricScheme R => Set.range p) h
  have he : (restrictionFactorization f g k h M).hom.app ⊤
      (M.presheaf.map (homOfLE (faceOpen_le_chartOpen R s i hi)).op x) =
        restrictSection f (M.restrict g) x := by
    rw [restrictionFactorization_hom_app]
    have hmap : M.presheaf.map (homOfLE (faceOpen_le_chartOpen R s i hi)).op ≫
        M.presheaf.map (eqToHom hImage).op =
          M.presheaf.map (homOfLE (g.image_mono (le_top : f ''ᵁ (⊤ : (faceScheme R s.val).Opens) ≤ ⊤))).op :=
      (M.presheaf.map_comp _ _).symm.trans (congrArg M.presheaf.map (Subsingleton.elim _ _))
    exact congrArg (fun p : Γ(M, chartOpen R i) ⟶ Γ(M, g ''ᵁ (f ''ᵁ ⊤)) => p x) hmap
  change specSectionCoordinate (restrictFrame f (frames i))
    ((restrictionFactorization f g k h M).hom.app ⊤
      (M.presheaf.map (homOfLE (faceOpen_le_chartOpen R s i hi)).op x)) = _
  rw [he]
  exact @specSectionCoordinate_restrict _ _ (CommRingCat.ofHom (restrictChartRing R hi).toRingHom)
    (faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi) _ (frames i) x

private noncomputable def chartSectionFromCoordinate {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i : MaximalChart) (x : ChartRing R (chartFacets i)) : Γ(M, chartOpen R i) :=
  (frames i).inv.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (ChartRing R (chartFacets i)))).inv x)

set_option backward.isDefEq.respectTransparency false in
private theorem chartSectionFromCoordinate_spec {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (i : MaximalChart) (x : ChartRing R (chartFacets i)) :
    specSectionCoordinate (frames i) (chartSectionFromCoordinate R frames i x) = x := by
  let e := Scheme.ΓSpecIso (CommRingCat.of (ChartRing R (chartFacets i)))
  unfold specSectionCoordinate chartSectionFromCoordinate
  have h : (frames i).inv.app ⊤ ≫ (frames i).hom.app ⊤ = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
    rfl
  have he := congrArg (fun f => f (e.inv x)) h
  change e.hom ((frames i).hom.app ⊤ ((frames i).inv.app ⊤ (e.inv x))) = x
  rw [show (frames i).hom.app ⊤ ((frames i).inv.app ⊤ (e.inv x)) = e.inv x from he]
  exact e.inv_hom_id_apply _

set_option backward.isDefEq.respectTransparency false in
private theorem chartSections_compatible {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (σ : (maximalChartFramesCocycle R frames).Section) :
    TopCat.Presheaf.IsCompatible M.presheaf (chartOpen R)
      (fun i => chartSectionFromCoordinate R frames i (σ.onChart i)) := by
  intro i j
  let s := overlapFace i j
  let a := chartSectionFromCoordinate R frames i (σ.onChart i)
  let b := chartSectionFromCoordinate R frames j (σ.onChart j)
  let x := M.presheaf.map (homOfLE (faceOpen_le_chartOpen R s i Finset.inter_subset_left)).op a
  let y := M.presheaf.map (homOfLE (faceOpen_le_chartOpen R s j Finset.inter_subset_right)).op b
  let eᵢ := restrictChartFrame R frames i s Finset.inter_subset_left
  let eⱼ := restrictChartFrame R frames j s Finset.inter_subset_right
  have hxi : specSectionCoordinate eᵢ x = restrictChartRing R Finset.inter_subset_left (σ.onChart i) := by
    exact (faceCoordinate_of_chartSection R frames i s Finset.inter_subset_left a).trans
      (congrArg (restrictChartRing R Finset.inter_subset_left) (chartSectionFromCoordinate_spec R frames i _))
  have hyj : specSectionCoordinate eⱼ y = restrictChartRing R Finset.inter_subset_right (σ.onChart j) := by
    exact (faceCoordinate_of_chartSection R frames j s Finset.inter_subset_right b).trans
      (congrArg (restrictChartRing R Finset.inter_subset_right) (chartSectionFromCoordinate_spec R frames j _))
  have hxy : x = y := by
    apply (ConcreteCategory.bijective_of_isIso (eᵢ.hom.app ⊤)).injective
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R s.val))).hom).injective
    change specSectionCoordinate eᵢ x = specSectionCoordinate eᵢ y
    rw [hxi, specSectionCoordinate_changeFrame eⱼ eᵢ y, hyj,
      ← maximalChartFramesCocycle_unit_eq_changeFrame R frames i j]
    exact (σ.compatible i j).symm
  let p := (eqToHom (commonFace_open_eq_inf R i j)).op
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map p)).injective
  change M.presheaf.map p (M.presheaf.map (TopologicalSpace.Opens.infLELeft (chartOpen R i) (chartOpen R j)).op a) =
    M.presheaf.map p (M.presheaf.map (TopologicalSpace.Opens.infLERight (chartOpen R i) (chartOpen R j)).op b)
  simp_rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact hxy

private theorem cocycleSection_ext {c : ToricUnitCocycle R} {a b : c.Section} (h : a.onChart = b.onChart) : a = b := by
  cases a
  cases b
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The global sections of a module with chart frames are exactly its compatible chart sections. -/
noncomputable def globalSectionsEquivCocycle {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M) :
    Γ(M, ⊤) ≃ (maximalChartFramesCocycle R frames).Section := by
  refine Equiv.ofBijective (globalSectionToCocycleSection R frames) ⟨?_, ?_⟩
  · intro x y h
    apply globalSection_eq_of_maximalChartCoordinates R frames
    intro i
    exact congrArg (fun σ : (maximalChartFramesCocycle R frames).Section => σ.onChart i) h
  · intro σ
    have hcover : iSup (chartOpen R) = ⊤ := by
      change (⨆ i : MaximalChart, (maximalChartInclusion R i) ''ᵁ
        (⊤ : (faceScheme R (chartFacets i)).Opens)) = ⊤
      simp only [Scheme.Hom.image_top_eq_opensRange]
      exact (maximalChartCover R).iSup_opensRange
    let E := globalSectionsEquivCover M (chartOpen R) hcover
    let a : {x : ∀ i, Γ(M, chartOpen R i) // TopCat.Presheaf.IsCompatible M.presheaf (chartOpen R) x} :=
      ⟨fun i => chartSectionFromCoordinate R frames i (σ.onChart i), chartSections_compatible R frames σ⟩
    let x := E.symm a
    refine ⟨x, cocycleSection_ext R (funext fun i => ?_)⟩
    have hi := congrArg
      (fun s : {x : ∀ i, Γ(M, chartOpen R i) // TopCat.Presheaf.IsCompatible M.presheaf (chartOpen R) x} =>
        s.val i) (E.apply_symm_apply a)
    change restrictSection (maximalChartInclusion R i) M x = chartSectionFromCoordinate R frames i (σ.onChart i) at hi
    change specSectionCoordinate (frames i) (restrictSection (maximalChartInclusion R i) M x) = σ.onChart i
    rw [hi, chartSectionFromCoordinate_spec]

/-- Effectivity of a geometric line bundle is detected by its three effective coordinates. -/
theorem lineBundleCoordinates_nonzero_section_iff_effective (K : Type u) [Field K]
    (M : (toricScheme K).Modules) [M.IsQuasicoherent] (h : HasLocalFrames M) :
    (∃ x : Γ(M, ⊤), x ≠ 0) ↔
      0 ≤ (effectiveCoordinates (lineBundleCoordinates K M h)).x ∧
      0 ≤ (effectiveCoordinates (lineBundleCoordinates K M h)).y ∧
      0 ≤ (effectiveCoordinates (lineBundleCoordinates K M h)).z := by
  constructor
  · rintro ⟨x, hx⟩
    exact lineBundleCoordinates_effective_of_nonzero_section K M h x hx
  · intro hcoord
    let frames := maximalChartFramesOfLocalFrames K M h
    let c := maximalChartFramesCocycle K frames
    obtain ⟨σ, i, hi⟩ := c.hasNonzeroSection_iff_effectiveCoordinates.mpr hcoord
    let E := globalSectionsEquivCocycle K frames
    refine ⟨E.symm σ, ?_⟩
    intro hx
    have he := congrArg (fun t : c.Section => t.onChart i) (E.apply_symm_apply σ)
    change maximalChartSectionCoordinate K frames (E.symm σ) i = σ.onChart i at he
    exact hi (he.symm.trans ((congrArg (fun x => maximalChartSectionCoordinate K frames x i) hx).trans
      (maximalChartSectionCoordinate_zero K frames i)))

end Uniruledness.AppendixA
