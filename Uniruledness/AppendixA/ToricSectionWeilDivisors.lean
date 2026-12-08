import Uniruledness.AppendixA.AffineChartRegularFunctions
import Uniruledness.AppendixA.AffinePicard
import Uniruledness.AppendixA.AffineChartFunctionField
import Uniruledness.AppendixA.CartierWeilComparison
import Uniruledness.AppendixA.ToricFaceIntersections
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
theorem toricSectionCartierEquations_equation {c : ToricUnitCocycle K} (σ : c.Section)
    (hσ : ∃ j, σ.onChart j ≠ 0) (i : MaximalChart) :
    ((toricSectionCartierEquations K σ hσ).equation i : (toricScheme K).functionField) =
      affineChartFunctionFieldMap (maximalChartInclusion K i) (σ.onChart i) := rfl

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

set_option backward.isDefEq.respectTransparency false in
private theorem sectionEquation_ratio_independent {c : ToricUnitCocycle K}
    (σ τ : c.Section) (hσ : ∃ j, σ.onChart j ≠ 0) (hτ : ∃ j, τ.onChart j ≠ 0)
    (i j : MaximalChart) :
    (sectionRationalEquation K σ hσ i : (toricScheme K).functionField) /
      (sectionRationalEquation K τ hτ i : (toricScheme K).functionField) =
    (sectionRationalEquation K σ hσ j : (toricScheme K).functionField) /
      (sectionRationalEquation K τ hτ j : (toricScheme K).functionField) := by
  let s := overlapFace i j
  let k := toricFaceInclusion K s
  let u := affineChartFunctionFieldMap k (c.unit i j)
  have hCoord (ρ : c.Section) (hρ : ∃ j, ρ.onChart j ≠ 0) :
      (sectionRationalEquation K ρ hρ i : (toricScheme K).functionField) =
        u * (sectionRationalEquation K ρ hρ j : (toricScheme K).functionField) :=
    (sectionCoordinates_compatible_in_functionField K ρ i j).symm
  apply (div_eq_div_iff (sectionRationalEquation K τ hτ i).ne_zero
    (sectionRationalEquation K τ hτ j).ne_zero).mpr
  rw [hCoord σ hσ, hCoord τ hτ]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Two nonzero sections for the same line-bundle cocycle give the same Weil class. -/
theorem toricSection_weilClass_eq {c : ToricUnitCocycle K} (σ τ : c.Section)
    (hσ : ∃ j, σ.onChart j ≠ 0) (hτ : ∃ j, τ.onChart j ≠ 0) :
    (toricSectionCartierEquations K σ hσ).toWeilClass =
      (toricSectionCartierEquations K τ hτ).toWeilClass := by
  let D := toricSectionCartierEquations K σ hσ
  let E := toricSectionCartierEquations K τ hτ
  let q : (toricScheme K).functionFieldˣ := Units.mk0
    ((D.equation 0 : (toricScheme K).functionField) / (E.equation 0 : (toricScheme K).functionField))
    (div_ne_zero (D.equation 0).ne_zero (E.equation 0).ne_zero)
  have hEq (i : MaximalChart) :
      (D.equation i : (toricScheme K).functionField) =
        (q : (toricScheme K).functionField) * (E.equation i : (toricScheme K).functionField) :=
    (div_eq_iff (E.equation i).ne_zero).mp (sectionEquation_ratio_independent K σ τ hσ hτ i 0)
  apply D.toWeilClass_eq_of_rational_rescaling E q
  intro i j x hi hj
  have hi' : x ∈ E.opens i := hi
  obtain ⟨a, ha⟩ := E.unit_ratio i j x hi' hj
  refine ⟨a, ha.trans ?_⟩
  rw [hEq i, Units.val_mul]
  apply (div_eq_div_iff (E.equation j).ne_zero (mul_ne_zero q.ne_zero (E.equation j).ne_zero)).mpr
  ring

/-- The Weil class of the zero divisor is independent of the nonzero global section. -/
theorem toricGlobalSection_weilClass_eq {M : (toricScheme K).Modules}
    (frames : MaximalChartFrames K M) (σ τ : Γ(M, ⊤)) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    (toricGlobalSectionCartierEquations K frames σ hσ).toWeilClass =
      (toricGlobalSectionCartierEquations K frames τ hτ).toWeilClass :=
  toricSection_weilClass_eq K _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Changing the chart frames of a global section preserves its Weil divisor. -/
theorem toricGlobalSection_weilDivisor_eq_of_frames {M : (toricScheme K).Modules}
    (frames frames' : MaximalChartFrames K M) (σ : Γ(M, ⊤)) (hσ : σ ≠ 0) :
    (toricGlobalSectionCartierEquations K frames σ hσ).toWeilDivisor =
      (toricGlobalSectionCartierEquations K frames' σ hσ).toWeilDivisor := by
  let X := toricScheme K
  let D := toricGlobalSectionCartierEquations K frames σ hσ
  let E := toricGlobalSectionCartierEquations K frames' σ hσ
  apply D.toWeilDivisor_eq E
  intro i j x hi hj
  have hjD : x ∈ D.opens j := hj
  obtain ⟨u, hu⟩ := D.unit_ratio i j x hi hjD
  let b : (ChartRing K (chartFacets j))ˣ :=
    specStructureModuleIsoUnit ((frames j).symm ≪≫ frames' j)
  let g := affineChartStalkMap (maximalChartInclusion K j) hjD
  let v := Units.map g.hom.toMonoidHom b
  let f := affineChartFunctionFieldMap (maximalChartInclusion K j)
  let L := algebraMap (X.presheaf.stalk x) X.functionField
  have hv : L (v : X.presheaf.stalk x) = f (b : ChartRing K (chartFacets j)) :=
    affineChartStalkMap_functionField (maximalChartInclusion K j) hjD (b : ChartRing K (chartFacets j))
  have hs : maximalChartSectionCoordinate K frames' σ j =
      (b : ChartRing K (chartFacets j)) * maximalChartSectionCoordinate K frames σ j :=
    specSectionCoordinate_changeFrame (frames j) (frames' j)
      (restrictSection (maximalChartInclusion K j) M σ)
  have hE : (E.equation j : X.functionField) =
      f (b : ChartRing K (chartFacets j)) * (D.equation j : X.functionField) :=
    (congrArg (fun a : ChartRing K (chartFacets j) => f a) hs).trans (f.hom.map_mul _ _)
  have hDiv : L (↑(u / v) : X.presheaf.stalk x) =
      L (u : X.presheaf.stalk x) / L (v : X.presheaf.stalk x) := by
    change ((Units.map L.toMonoidHom (u / v) : X.functionFieldˣ) : X.functionField) = _
    rw [map_div, Units.val_div_eq_div_val] <;> rfl
  refine ⟨u / v, hDiv.trans ?_⟩
  change L (u : X.presheaf.stalk x) / L (v : X.presheaf.stalk x) =
    (D.equation i : X.functionField) / (E.equation j : X.functionField)
  have hu' : L (u : X.presheaf.stalk x) =
    (D.equation i : X.functionField) / (D.equation j : X.functionField) := hu
  rw [hu', hv, hE]
  rw [div_div, mul_comm (D.equation j : X.functionField)]

/-- The Weil class of a zero divisor depends only on the framed toric line bundle. -/
theorem toricGlobalSection_weilClass_eq_of_frames {M : (toricScheme K).Modules}
    (frames frames' : MaximalChartFrames K M) (σ τ : Γ(M, ⊤)) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    (toricGlobalSectionCartierEquations K frames σ hσ).toWeilClass =
      (toricGlobalSectionCartierEquations K frames' τ hτ).toWeilClass := by
  calc
    _ = (toricGlobalSectionCartierEquations K frames τ hτ).toWeilClass :=
      toricGlobalSection_weilClass_eq K frames σ τ hσ hτ
    _ = _ := congrArg (QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range)
      (toricGlobalSection_weilDivisor_eq_of_frames K frames frames' τ hτ)

set_option backward.isDefEq.respectTransparency false in
private theorem toricFaceFunctionFieldMap_restrict {s t : FanFace} (h : s ≤ t)
    (a : ChartRing K t.val) :
    affineChartFunctionFieldMap (toricFaceInclusion K s) (restrictChartRing K h a) =
      affineChartFunctionFieldMap (toricFaceInclusion K t) a := by
  let p := CommRingCat.ofHom (restrictChartRing K h).toRingHom
  let _ : IsOpenImmersion (Spec.map p) :=
    inferInstanceAs (IsOpenImmersion (fanFaceMap K h))
  have hcomp : Spec.map p ≫ toricFaceInclusion K t = toricFaceInclusion K s :=
    fanFaceMap_comp_toricFaceInclusion K h
  have he := affineChartFunctionFieldMap_restrict (toricFaceInclusion K t) p
    (toricFaceInclusion K s) hcomp
  exact congrArg (fun g : CommRingCat.of (ChartRing K t.val) ⟶ (toricScheme K).functionField =>
    g a) he

set_option backward.isDefEq.respectTransparency false in
/-- A transition unit regarded as an invertible rational function. -/
noncomputable def toricFunctionFieldTransition (c : ToricUnitCocycle K) (i j : MaximalChart) :
    (toricScheme K).functionFieldˣ :=
  Units.map (affineChartFunctionFieldMap (toricFaceInclusion K (overlapFace i j))).hom.toMonoidHom
    (c.unit i j)

set_option backward.isDefEq.respectTransparency false in
theorem toricFunctionFieldTransition_cocycle (c : ToricUnitCocycle K) (i j k : MaximalChart) :
    toricFunctionFieldTransition K c i j * toricFunctionFieldTransition K c j k =
      toricFunctionFieldTransition K c i k := by
  let g := affineChartFunctionFieldMap (toricFaceInclusion K emptyFanFace)
  have hRestrict (a b : MaximalChart) :
      Units.map g.hom.toMonoidHom
        (restrictOverlapUnit K (Finset.empty_subset (chartFacets a))
          (Finset.empty_subset (chartFacets b)) (c.unit a b)) =
        toricFunctionFieldTransition K c a b := by
    apply Units.ext
    exact toricFaceFunctionFieldMap_restrict K
      (show emptyFanFace ≤ overlapFace a b from Finset.empty_subset _) (c.unit a b)
  have h := c.cocycle i j k (s := ∅) (Finset.empty_subset _)
    (Finset.empty_subset _) (Finset.empty_subset _)
  simpa only [map_mul, hRestrict] using congrArg (Units.map g.hom.toMonoidHom) h

set_option backward.isDefEq.respectTransparency false in
/-- Relative to chart zero, the transition units give rational local equations. -/
noncomputable def toricCocycleCartierEquations (c : ToricUnitCocycle K) :
    RationalCartierEquations (toricScheme K) MaximalChart where
  opens i := maximalChartInclusion K i ''ᵁ ⊤
  cover := by
    simp only [Scheme.Hom.image_top_eq_opensRange]
    exact (maximalChartCover K).iSup_opensRange
  equation i := toricFunctionFieldTransition K c i 0
  unit_ratio i j x hi hj := by
    let k := toricFaceInclusion K (overlapFace i j)
    have hx : x ∈ k ''ᵁ ⊤ := by
      rw [Scheme.Hom.image_top_eq_opensRange] at hi hj ⊢
      have h := toricFaceInclusion_opensRange_intersection K (maximalFace i) (maximalFace j)
      change x ∈ (toricFaceInclusion K (fanFaceIntersection (maximalFace i) (maximalFace j))).opensRange
      rw [h]
      exact ⟨hi, hj⟩
    let a := Units.map (affineChartStalkMap k hx).hom.toMonoidHom (c.unit i j)
    refine ⟨a, ?_⟩
    change algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField
        (affineChartStalkMap k hx (c.unit i j)) = _
    rw [affineChartStalkMap_functionField]
    have h : toricFunctionFieldTransition K c i j =
        toricFunctionFieldTransition K c i 0 / toricFunctionFieldTransition K c j 0 :=
      eq_div_of_mul_eq' (toricFunctionFieldTransition_cocycle K c i j 0)
    change (toricFunctionFieldTransition K c i j : (toricScheme K).functionField) = _
    rw [h, Units.val_div_eq_div_val]

/-- The Weil divisor class defined by a toric cocycle. -/
noncomputable def toricCocycleWeilClass (c : ToricUnitCocycle K) :
    WeilDivisorClassGroup (X := toricScheme K) :=
  (toricCocycleCartierEquations K c).toWeilClass

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero section represents the Weil class of its cocycle. -/
theorem toricSection_weilClass_eq_cocycle {c : ToricUnitCocycle K} (σ : c.Section)
    (hσ : ∃ j, σ.onChart j ≠ 0) :
    (toricSectionCartierEquations K σ hσ).toWeilClass = toricCocycleWeilClass K c := by
  let X := toricScheme K
  let D := toricSectionCartierEquations K σ hσ
  let E := toricCocycleCartierEquations K c
  let q := D.equation 0
  have hEq (i : MaximalChart) : (D.equation i : X.functionField) =
      (q : X.functionField) * (E.equation i : X.functionField) := by
    rw [mul_comm]
    exact (sectionCoordinates_compatible_in_functionField K σ i 0).symm
  apply D.toWeilClass_eq_of_rational_rescaling E q
  intro i j x hi hj
  have hi' : x ∈ E.opens i := hi
  obtain ⟨a, ha⟩ := E.unit_ratio i j x hi' hj
  refine ⟨a, ha.trans ?_⟩
  rw [hEq i, Units.val_mul]
  apply (div_eq_div_iff (E.equation j).ne_zero (mul_ne_zero q.ne_zero (E.equation j).ne_zero)).mpr
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A toric cocycle has a nonzero section exactly when its Weil class has an effective representative. -/
theorem toricCocycle_hasNonzeroSection_iff_effectiveWeilClass (c : ToricUnitCocycle K) :
    c.HasNonzeroSection ↔
      ∃ E : AlgebraicCycle.weilDivisors (toricScheme K) ℤ, (∀ x, 0 ≤ E.val x) ∧
        QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range E =
          toricCocycleWeilClass K c := by
  constructor
  · rintro ⟨σ, hσ⟩
    let D := toricSectionCartierEquations K σ hσ
    exact ⟨D.toWeilDivisor, D.toCycle_nonneg (toricSectionCartierEquations_isEffective K σ hσ),
      toricSection_weilClass_eq_cocycle K σ hσ⟩
  · rintro ⟨E, hE, hClass⟩
    let X := toricScheme K
    let D := toricCocycleCartierEquations K c
    let q := QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range
    have hEq : q (E - D.toWeilDivisor) = 0 := by
      rw [map_sub]
      change q E - toricCocycleWeilClass K c = 0
      rw [hClass, sub_self]
    obtain ⟨g, hg⟩ := (QuotientAddGroup.eq_zero_iff (E - D.toWeilDivisor)).mp hEq
    let w (i : MaximalChart) := D.equation i * g.toMul
    have hRegular (i : MaximalChart) :
        ∃ a : ChartRing K (chartFacets i),
          affineChartFunctionFieldMap (maximalChartInclusion K i) a = (w i : X.functionField) := by
      let f : Spec (CommRingCat.of (ChartRing K (chartFacets i))) ⟶ X := maximalChartInclusion K i
      let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
      let _ : IsIntegral (Spec (CommRingCat.of (ChartRing K (chartFacets i)))) :=
        faceScheme_isIntegral K _
      let _ : UniqueFactorizationMonoid (ChartRing K (chartFacets i)) :=
        maximalChartRing_uniqueFactorization K i
      apply exists_affineCoordinate_of_nonneg_orders f _ (w i).ne_zero
      intro p _
      have hChart : f p ∈ D.opens i := ⟨p, trivial, rfl⟩
      have ha := D.toCycle_apply hChart
      have hb := congrArg (fun F : AlgebraicCycle.weilDivisors X ℤ => F.val (f p)) hg
      change Scheme.ord (g.toMul : X.functionField) (f p) = E.val (f p) - D.toCycle (f p) at hb
      rw [show (w i : X.functionField) = D.equation i * (g.toMul : X.functionField) from rfl,
        Scheme.ord_mul (D.equation i).ne_zero g.toMul.ne_zero, hb, ← ha]
      have := hE (f p)
      omega
    choose a ha using hRegular
    let σ : c.Section :=
      { onChart := a
        compatible := fun i j => by
          let s := overlapFace i j
          let f := toricFaceInclusion K s
          let F := affineChartFunctionFieldMap f
          apply affineChartFunctionFieldMap_injective f
          rw [F.hom.map_mul, toricFace_apply_restrict K j s Finset.inter_subset_right,
            toricFace_apply_restrict K i s Finset.inter_subset_left, ha j, ha i]
          have h := congrArg (fun u : X.functionFieldˣ => (u : X.functionField))
            (toricFunctionFieldTransition_cocycle K c i j 0)
          change (toricFunctionFieldTransition K c i j : X.functionField) *
            ((toricFunctionFieldTransition K c j 0 : X.functionField) * (g.toMul : X.functionField)) =
            (toricFunctionFieldTransition K c i 0 : X.functionField) * (g.toMul : X.functionField)
          rw [← mul_assoc, ← Units.val_mul, h] }
    refine ⟨σ, 0, ?_⟩
    intro hz
    change a 0 = 0 at hz
    exact (w 0).ne_zero ((ha 0).symm.trans (by rw [hz, map_zero]))

/-- The class of a nonzero global section agrees with the class from its chart transitions. -/
theorem toricGlobalSection_weilClass_eq_cocycle {M : (toricScheme K).Modules}
    (frames : MaximalChartFrames K M) (σ : Γ(M, ⊤)) (hσ : σ ≠ 0) :
    (toricGlobalSectionCartierEquations K frames σ hσ).toWeilClass =
      toricCocycleWeilClass K (maximalChartFramesCocycle K frames) :=
  toricSection_weilClass_eq_cocycle K _ _

set_option backward.isDefEq.respectTransparency false in
/-- Scalar changes of the toric chart frames preserve the associated Weil divisor. -/
theorem toricCocycle_weilDivisor_eq_of_scalarGauge {c d : ToricUnitCocycle K}
    (h : c.ScalarGauge d) :
    (toricCocycleCartierEquations K c).toWeilDivisor =
      (toricCocycleCartierEquations K d).toWeilDivisor := by
  obtain ⟨a, ha⟩ := h
  let X := toricScheme K
  let D := toricCocycleCartierEquations K c
  let E := toricCocycleCartierEquations K d
  apply D.toWeilDivisor_eq E
  intro i j x hi hj
  have hiE : x ∈ E.opens i := hi
  obtain ⟨v, hv⟩ := E.unit_ratio i j x hiE hj
  let b := a i / a 0
  let g := affineChartStalkMap (maximalChartInclusion K i) hi
  let u := Units.map (g.hom.toMonoidHom.comp
    (algebraMap K (ChartRing K (chartFacets i))).toMonoidHom) b
  let L := algebraMap (X.presheaf.stalk x) X.functionField
  let s := overlapFace i 0
  let k := affineChartFunctionFieldMap (toricFaceInclusion K s)
  let m := algebraMap K (ChartRing K s.val) (b : K)
  have hu : L (u : X.presheaf.stalk x) = k m := by
    have he := affineChartStalkMap_functionField (maximalChartInclusion K i) hi
      (algebraMap K (ChartRing K (chartFacets i)) (b : K))
    refine he.trans ?_
    have hh := toricFace_apply_restrict K i s Finset.inter_subset_left
      (algebraMap K (ChartRing K (chartFacets i)) (b : K))
    rw [AlgHom.commutes] at hh
    exact hh.symm
  have hEq : (D.equation i : X.functionField) =
      L (u : X.presheaf.stalk x) * (E.equation i : X.functionField) := by
    change k (c.unit i 0) = L (u : X.presheaf.stalk x) * k (d.unit i 0)
    rw [ha i 0, Units.val_mul, chartMonomialUnit_zero_exponent, hu]
    exact k.hom.map_mul _ _
  refine ⟨u * v, ?_⟩
  change L ((u : X.presheaf.stalk x) * v) =
    (D.equation i : X.functionField) / (E.equation j : X.functionField)
  have hv' : L (v : X.presheaf.stalk x) =
      (E.equation i : X.functionField) / (E.equation j : X.functionField) := hv
  rw [map_mul, hv', hEq, mul_div_assoc]

/-- The Weil class of a toric cocycle depends only on its three Cartier coordinates. -/
theorem toricCocycleWeilClass_eq_of_coordinates {c d : ToricUnitCocycle K}
    (h : c.coordinates = d.coordinates) : toricCocycleWeilClass K c = toricCocycleWeilClass K d :=
  congrArg (QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range)
    (toricCocycle_weilDivisor_eq_of_scalarGauge K ((c.scalarGauge_iff_coordinates d).mpr h))

/-- The map from chart Cartier classes to the geometric Weil divisor class group. -/
noncomputable def chartCartierWeilClass : ChartCartierClass K → WeilDivisorClassGroup (X := toricScheme K) :=
  Quotient.lift (toricCocycleWeilClass K) (fun c d h =>
    toricCocycleWeilClass_eq_of_coordinates K ((c.scalarGauge_iff_coordinates d).mp h))

set_option backward.isDefEq.respectTransparency false in
/-- Tensor product of toric cocycles adds their associated Weil divisors. -/
theorem toricCocycle_weilDivisor_tensor (c d : ToricUnitCocycle K) :
    (toricCocycleCartierEquations K (c.tensor d)).toWeilDivisor =
      (toricCocycleCartierEquations K c).toWeilDivisor +
        (toricCocycleCartierEquations K d).toWeilDivisor := by
  let A := toricCocycleCartierEquations K (c.tensor d)
  let C := toricCocycleCartierEquations K c
  let D := toricCocycleCartierEquations K d
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  have hx : x ∈ ⨆ i, A.opens i := by rw [A.cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hiC : x ∈ C.opens i := hi
  have hiD : x ∈ D.opens i := hi
  change A.toCycle x = C.toCycle x + D.toCycle x
  rw [A.toCycle_apply hi, C.toCycle_apply hiC, D.toCycle_apply hiD]
  have h : A.equation i = C.equation i * D.equation i :=
    (Units.map (affineChartFunctionFieldMap (toricFaceInclusion K (overlapFace i 0))).hom.toMonoidHom).map_mul _ _
  rw [h, Units.val_mul]
  exact Scheme.ord_mul (C.equation i).ne_zero (D.equation i).ne_zero

/-- Tensor products map to sums in the Weil divisor class group. -/
theorem toricCocycleWeilClass_tensor (c d : ToricUnitCocycle K) :
    toricCocycleWeilClass K (c.tensor d) =
      toricCocycleWeilClass K c + toricCocycleWeilClass K d := by
  let p := QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range
  exact (congrArg p (toricCocycle_weilDivisor_tensor K c d)).trans (map_add p _ _)

end Uniruledness.AppendixA
