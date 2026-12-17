import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AbelianCover.SchemeModuleSectionPullback
import Uniruledness.AppendixA.AffineChartFunctionField
import Uniruledness.AppendixA.ToricCocycleDescent

/-!
# Transition functions of the actual toric line sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem schemeLineFrame_changeCoefficient_smul {X Y : Scheme.{u}} (M : X.Modules)
    (q : Y ⟶ X) [IsOpenImmersion q] (E F : M.restrict q ≅ structureModule Y)
    (a : Γ(X, q.opensRange))
    (ha : (q.appIso ⊤).hom (X.presheaf.map (eqToHom q.image_top_eq_opensRange).op a) =
      (F.inv ≫ E.hom).app ⊤ (1 : Γ(Y, ⊤))) :
    a • (schemeLineFrameOfOpenImmersionTrivialization M q E).sectionValue =
      (schemeLineFrameOfOpenImmersionTrivialization M q F).sectionValue := by
  let s := schemeLineFrameOfOpenImmersionTrivialization M q E
  let t := schemeLineFrameOfOpenImmersionTrivialization M q F
  obtain ⟨b, hb⟩ := (s.isGenerator q.opensRange le_rfl).surjective t.sectionValue
  have hId : (homOfLE (le_rfl : q.opensRange ≤ q.opensRange)).op = 𝟙 (op q.opensRange) := Subsingleton.elim _ _
  have hSelf : moduleSectionRestriction M (le_rfl : q.opensRange ≤ q.opensRange) s.sectionValue =
      s.sectionValue := by
    unfold moduleSectionRestriction
    rw [hId]
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op q.opensRange)) s.sectionValue
  have hb' : b • s.sectionValue = t.sectionValue := by
    simpa only [hSelf] using hb
  have hCoeff := schemeLineFrameOfOpenImmersionTrivialization_changeCoefficient M q E F b hb'
  have he : a = b := by
    apply (ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom q.image_top_eq_opensRange).op)).injective
    apply (ConcreteCategory.bijective_of_isIso (q.appIso ⊤).hom).injective
    exact ha.trans hCoeff.symm
  rw [he]
  exact hb'

variable (K : Type u) [Field K]

local instance toricFrameIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance toricFrameMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i
local instance toricFrameFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

private abbrev V (i : MaximalChart) := (maximalChartInclusion K i).opensRange
private abbrev W (s : FanFace) := toricFaceInclusion K s ''ᵁ ⊤

private def toricFaceChartCoordinates (s : FanFace) : CommRingCat.of (ChartRing K s.val) ≅ Γ(toricScheme K, W K s) :=
  @affineChartCoordinates (toricScheme K) (CommRingCat.of (ChartRing K s.val))
    (toricFaceInclusion K s) (toricFaceInclusion_isOpenImmersion K s)

/-- The section generator on a maximal chart of the descended toric line. -/
def toricCocycleLineFrame (c : ToricUnitCocycle K) (i : MaximalChart) :
    SchemeLineFrame (cocycleGluedModule K c) (V K i) :=
  schemeLineFrameOfOpenImmersionTrivialization _ _ (cocycleGluedModuleChartFrames K c i)

/-- The actual regular function on the image of a toric face with the
given affine ring coordinate. -/
def toricFaceSectionAtRange (s : FanFace) (a : ChartRing K s.val) : Γ(toricScheme K, (toricFaceInclusion K s).opensRange) :=
  (toricScheme K).presheaf.map (eqToHom (toricFaceInclusion K s).image_top_eq_opensRange.symm).op
    ((toricFaceChartCoordinates K s).hom a)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common face the two regular section frames differ by the
specified Cartier transition function under the actual coordinate map. -/
theorem toricCocycleLineFrame_transition (c : ToricUnitCocycle K) (i j : MaximalChart)
    (hi : (toricFaceInclusion K (overlapFace i j)).opensRange ≤ V K i)
    (hj : (toricFaceInclusion K (overlapFace i j)).opensRange ≤ V K j) :
    moduleSectionRestriction (cocycleGluedModule K c) hj (toricCocycleLineFrame K c j).sectionValue =
      toricFaceSectionAtRange K (overlapFace i j) (c.unit i j) •
        moduleSectionRestriction (cocycleGluedModule K c) hi (toricCocycleLineFrame K c i).sectionValue := by
  let s := overlapFace i j
  let M := cocycleGluedModule K c
  let q := toricFaceInclusion K s
  let E := cocycleGluedModuleChartFrames K c
  let r := restrictChartFrame K E i s Finset.inter_subset_left
  let t := restrictChartFrame K E j s Finset.inter_subset_right
  have hI : moduleSectionRestriction M hi (toricCocycleLineFrame K c i).sectionValue =
      (schemeLineFrameOfOpenImmersionTrivialization M q r).sectionValue := by
    let g := faceMap K (Finset.inter_subset_left : s.val ⊆ chartFacets i)
    letI : IsOpenImmersion g := faceMap_isOpenImmersion K Finset.Subset.rfl Finset.inter_subset_left
    exact schemeLineFrameOfOpenImmersionTrivialization_restrict_factorization M g
      (maximalChartInclusion K i) q (faceMap_comp_maximalChartInclusion K s i _) (E i) hi
  have hJ : moduleSectionRestriction M hj (toricCocycleLineFrame K c j).sectionValue =
      (schemeLineFrameOfOpenImmersionTrivialization M q t).sectionValue := by
    let g := faceMap K (Finset.inter_subset_right : s.val ⊆ chartFacets j)
    letI : IsOpenImmersion g := faceMap_isOpenImmersion K Finset.Subset.rfl Finset.inter_subset_right
    exact schemeLineFrameOfOpenImmersionTrivialization_restrict_factorization M g
      (maximalChartInclusion K j) q (faceMap_comp_maximalChartInclusion K s j _) (E j) hj
  rw [hI, hJ]
  symm
  apply schemeLineFrame_changeCoefficient_smul M q r t
  let A := CommRingCat.of (ChartRing K s.val)
  have hc : specStructureModuleIsoUnit (t.symm ≪≫ r) = c.unit i j :=
    (maximalChartFramesCocycle_unit_eq_changeFrame K E i j).symm.trans
      (congrArg (fun z : ToricUnitCocycle K => z.unit i j) (cocycleGluedModuleChartFrames_cocycle K c))
  have hval := congrArg (fun z : Aˣ => (z : A)) hc
  change (Scheme.ΓSpecIso A).hom ((t.inv ≫ r.hom).app ⊤ (1 : Γ(Spec A, ⊤))) = (c.unit i j : A) at hval
  let v := q.image_top_eq_opensRange
  have hBack (z : Γ(toricScheme K, W K s)) : (toricScheme K).presheaf.map (eqToHom v).op
      ((toricScheme K).presheaf.map (eqToHom v.symm).op z) = z := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      show (eqToHom v.symm).op ≫ (eqToHom v).op = 𝟙 (op (W K s)) from Subsingleton.elim _ _]
    exact ConcreteCategory.congr_hom ((toricScheme K).presheaf.map_id (op (W K s))) z
  change (q.appIso ⊤).hom ((toricScheme K).presheaf.map (eqToHom v).op
      ((toricScheme K).presheaf.map (eqToHom v.symm).op ((toricFaceChartCoordinates K s).hom (c.unit i j)))) = _
  rw [hBack]
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective
  change (Scheme.ΓSpecIso A).hom ((q.appIso ⊤).hom ((q.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv (c.unit i j)))) = _
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact hval.symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transition of the pulled-back toric section frames is the
pullback of the regular toric coefficient, on every smaller base open. -/
theorem toricCocycleLineFrame_pullback_transition {Y : Scheme.{u}} (p : Y ⟶ toricScheme K)
    (c : ToricUnitCocycle K) (i j : MaximalChart) (U : (toricScheme K).Opens) (hU : U ≤ W K (overlapFace i j))
    (hi : (toricFaceInclusion K (overlapFace i j)).opensRange ≤ V K i)
    (hj : (toricFaceInclusion K (overlapFace i j)).opensRange ≤ V K j) :
    let M := cocycleGluedModule K c
    let N := (Scheme.Modules.pullback p).obj M
    let h := hU.trans (le_of_eq (toricFaceInclusion K (overlapFace i j)).image_top_eq_opensRange)
    let a := (toricScheme K).presheaf.map (homOfLE hU).op
      ((toricFaceChartCoordinates K (overlapFace i j)).hom (c.unit i j))
    moduleSectionRestriction N (p.preimage_mono (h.trans hj))
        (schemeModuleSectionPullback p M (toricCocycleLineFrame K c j).sectionValue) =
      p.app U a • moduleSectionRestriction N (p.preimage_mono (h.trans hi))
        (schemeModuleSectionPullback p M (toricCocycleLineFrame K c i).sectionValue) := by
  let s := overlapFace i j
  let q := toricFaceInclusion K s
  let M := cocycleGluedModule K c
  let h : U ≤ q.opensRange := hU.trans (le_of_eq q.image_top_eq_opensRange)
  let a := (toricScheme K).presheaf.map (homOfLE hU).op ((toricFaceChartCoordinates K s).hom (c.unit i j))
  have ha : (toricScheme K).presheaf.map (homOfLE h).op (toricFaceSectionAtRange K s (c.unit i j)) = a := by
    change (toricScheme K).presheaf.map _ ((toricScheme K).presheaf.map _ _) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun k => (toricScheme K).presheaf.map k ((toricFaceChartCoordinates K s).hom (c.unit i j)))
      (Subsingleton.elim _ (homOfLE hU).op)
  have hs := congrArg (moduleSectionRestriction M h) (toricCocycleLineFrame_transition K c i j hi hj)
  change moduleSectionRestriction M h (moduleSectionRestriction M hj (toricCocycleLineFrame K c j).sectionValue) =
    M.val.map (homOfLE h).op (toricFaceSectionAtRange K s (c.unit i j) •
      moduleSectionRestriction M hi (toricCocycleLineFrame K c i).sectionValue) at hs
  rw [M.val.map_smul] at hs
  change moduleSectionRestriction M h (moduleSectionRestriction M hj (toricCocycleLineFrame K c j).sectionValue) =
    (toricScheme K).presheaf.map (homOfLE h).op (toricFaceSectionAtRange K s (c.unit i j)) •
      moduleSectionRestriction M h (moduleSectionRestriction M hi (toricCocycleLineFrame K c i).sectionValue) at hs
  rw [moduleSectionRestriction_comp, moduleSectionRestriction_comp, ha] at hs
  have hP := congrArg (schemeModuleSectionPullback p M) hs
  change schemeModuleSectionPullback p M (moduleRes M (h.trans hj) (toricCocycleLineFrame K c j).sectionValue) =
    schemeModuleSectionPullback p M (a • moduleRes M (h.trans hi) (toricCocycleLineFrame K c i).sectionValue) at hP
  rw [schemeModuleSectionPullback_smul, schemeModuleSectionPullback_restrict, schemeModuleSectionPullback_restrict] at hP
  exact hP

end

end Uniruledness.AbelianCover
