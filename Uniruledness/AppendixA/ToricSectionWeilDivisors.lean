import Uniruledness.AppendixA.AffineChartFunctionField
import Uniruledness.AppendixA.CartierWeilComparison
import Uniruledness.AppendixA.ToricGeometricSections
import Uniruledness.AppendixA.ToricSmooth

/-!
# The effective divisor of a toric line bundle section
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (K : Type u) [Field K]

local instance sectionWeil_toricIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance sectionWeil_toricNoetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

local instance sectionWeil_maximalChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

local instance sectionWeil_faceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance sectionWeil_faceIntegral (s : Finset (Fin 6)) : IsIntegral (faceScheme K s) :=
  faceScheme_isIntegral K s

private theorem sectionCoordinate_ne_zero {c : ToricUnitCocycle K} (σ : c.Section)
    (hσ : ∃ j, σ.onChart j ≠ 0) (i : MaximalChart) : σ.onChart i ≠ 0 := by
  obtain ⟨j, hj⟩ := hσ
  intro hi
  apply hj
  apply restrictChartRing_injective K
    (Finset.inter_subset_left : chartOverlap j i ⊆ chartFacets j)
  have h := σ.compatible j i
  rw [hi, map_zero, mul_zero] at h
  simpa only [map_zero] using h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem toricFace_apply_restrict (i : MaximalChart) (s : FanFace)
    (hs : s.val ⊆ chartFacets i) (a : ChartRing K (chartFacets i)) :
    affineChartFunctionFieldMap (toricFaceInclusion K s) (restrictChartRing K hs a) =
      affineChartFunctionFieldMap (maximalChartInclusion K i) a := by
  let f := maximalChartInclusion K i
  let p := CommRingCat.ofHom (restrictChartRing K hs).toRingHom
  letI : IsOpenImmersion (Spec.map p) :=
    faceMap_isOpenImmersion K (Finset.Subset.rfl : chartFacets i ⊆ _) hs
  have he : Spec.map p ≫ f = toricFaceInclusion K s :=
    faceMap_comp_maximalChartInclusion K s i hs
  have h := affineChartFunctionFieldMap_restrict f p (toricFaceInclusion K s) he
  exact congrArg (fun k : CommRingCat.of (ChartRing K (chartFacets i)) ⟶
    (toricScheme K).functionField => k a) h

set_option backward.isDefEq.respectTransparency false in
private theorem sectionCoordinates_compatible_in_functionField {c : ToricUnitCocycle K}
    (σ : c.Section) (i j : MaximalChart) :
    affineChartFunctionFieldMap (toricFaceInclusion K (overlapFace i j)) (c.unit i j) *
        affineChartFunctionFieldMap (maximalChartInclusion K j) (σ.onChart j) =
      affineChartFunctionFieldMap (maximalChartInclusion K i) (σ.onChart i) := by
  let s := overlapFace i j
  let k := affineChartFunctionFieldMap (toricFaceInclusion K s)
  let a := restrictChartRing K (Finset.inter_subset_left : s.val ⊆ chartFacets i) (σ.onChart i)
  let b := restrictChartRing K (Finset.inter_subset_right : s.val ⊆ chartFacets j) (σ.onChart j)
  calc
    _ = k (c.unit i j) * k b :=
      congrArg (fun y => k (c.unit i j) * y)
        (toricFace_apply_restrict K j s Finset.inter_subset_right (σ.onChart j)).symm
    _ = k ((c.unit i j : ChartRing K s.val) * b) := (k.hom.map_mul _ _).symm
    _ = k a := congrArg (fun y : ChartRing K s.val => k y) (σ.compatible i j)
    _ = _ := toricFace_apply_restrict K i s Finset.inter_subset_left (σ.onChart i)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sectionRationalEquation {c : ToricUnitCocycle K}
    (σ : c.Section) (hσ : ∃ j, σ.onChart j ≠ 0) (i : MaximalChart) :
    (toricScheme K).functionFieldˣ :=
  Units.mk0 (affineChartFunctionFieldMap (maximalChartInclusion K i) (σ.onChart i))
    (by
      intro h
      apply sectionCoordinate_ne_zero K σ hσ i
      apply affineChartFunctionFieldMap_injective (maximalChartInclusion K i)
      simpa only [map_zero] using h)

set_option backward.isDefEq.respectTransparency false in
/-- Nonzero compatible section coordinates give local Cartier equations. -/
noncomputable def toricSectionCartierEquations {c : ToricUnitCocycle K}
    (σ : c.Section) (hσ : ∃ j, σ.onChart j ≠ 0) : RationalCartierEquations (toricScheme K) MaximalChart where
  opens i := maximalChartInclusion K i ''ᵁ ⊤
  cover := by
    simp only [Scheme.Hom.image_top_eq_opensRange]
    exact (maximalChartCover K).iSup_opensRange
  equation := sectionRationalEquation K σ hσ
  unit_ratio i j x hi hj := by
    obtain ⟨yi, _, hyi⟩ := hi
    obtain ⟨yj, _, hyj⟩ := hj
    obtain ⟨z, hzi, _⟩ := (maximalChartInclusion_eq_iff K yi yj).mp (hyi.trans hyj.symm)
    let s := overlapFace i j
    let k := toricFaceInclusion K s
    have hx : x ∈ k ''ᵁ ⊤ := by
      refine ⟨z, trivial, ?_⟩
      have he := congrArg (fun a : faceScheme K s.val ⟶ toricScheme K => a z)
        (faceMap_comp_maximalChartInclusion K s i Finset.inter_subset_left)
      exact he.symm.trans ((congrArg (maximalChartInclusion K i) hzi).trans hyi)
    let a := Units.map (affineChartStalkMap k hx).hom.toMonoidHom (c.unit i j)
    refine ⟨a, ?_⟩
    change algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField
        (affineChartStalkMap k hx (c.unit i j)) =
      (sectionRationalEquation K σ hσ i : (toricScheme K).functionField) /
      (sectionRationalEquation K σ hσ j : (toricScheme K).functionField)
    rw [affineChartStalkMap_functionField]
    apply (eq_div_iff (sectionRationalEquation K σ hσ j).ne_zero).mpr
    exact sectionCoordinates_compatible_in_functionField K σ i j

set_option backward.isDefEq.respectTransparency false in
/-- The local equations from a regular section are effective. -/
theorem toricSectionCartierEquations_isEffective {c : ToricUnitCocycle K}
    (σ : c.Section) (hσ : ∃ j, σ.onChart j ≠ 0) :
    (toricSectionCartierEquations K σ hσ).IsEffective := by
  intro i x hx
  exact ⟨affineChartStalkMap (maximalChartInclusion K i) hx (σ.onChart i),
    affineChartStalkMap_functionField (maximalChartInclusion K i) hx (σ.onChart i)⟩

/-- A nonzero global section of a framed toric line bundle determines an effective divisor. -/
noncomputable def toricGlobalSectionCartierEquations {M : (toricScheme K).Modules}
    (frames : MaximalChartFrames K M) (σ : Γ(M, ⊤)) (hσ : σ ≠ 0) :
    RationalCartierEquations (toricScheme K) MaximalChart :=
  toricSectionCartierEquations K (globalSectionToCocycleSection K frames σ) (by
    by_contra! h
    apply hσ
    apply globalSection_eq_of_maximalChartCoordinates K frames
    intro i
    rw [maximalChartSectionCoordinate_zero]
    exact h i)

/-- The zero divisor of a nonzero global section has nonnegative degree. -/
theorem toricGlobalSection_degree_nonneg {M : (toricScheme K).Modules}
    (frames : MaximalChartFrames K M) (σ : Γ(M, ⊤)) (hσ : σ ≠ 0) :
    0 ≤ AlgebraicCycle.degree (toricStructureMap K)
      (toricGlobalSectionCartierEquations K frames σ hσ).toCycle := by
  apply RationalCartierEquations.degree_nonneg
  exact toricSectionCartierEquations_isEffective K _ _

end Uniruledness.AppendixA
