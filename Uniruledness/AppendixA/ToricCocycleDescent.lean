import Uniruledness.AppendixA.ModulePushforwardUnits
import Uniruledness.AppendixA.ModuleSectionLimits
import Uniruledness.AppendixA.ToricOpens

/-!
# The module of sections compatible with a toric cocycle

The two restrictions from maximal charts to their common face differ
by the transition unit. The kernel of their difference is the module
of compatible sections.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable (R : Type u) [CommRing R]

private noncomputable def chartDirectImage (i : MaximalChart) : (toricScheme R).Modules :=
  (Scheme.Modules.pushforward (maximalChartInclusion R i)).obj (structureModule (faceScheme R (chartFacets i)))

private noncomputable def faceDirectImage (s : FanFace) : (toricScheme R).Modules :=
  (Scheme.Modules.pushforward (toricFaceInclusion R s)).obj (structureModule (faceScheme R s.val))

private noncomputable def chartDirectImageRestrict (i : MaximalChart) (s : FanFace)
    (h : s.val ⊆ chartFacets i) : chartDirectImage R i ⟶ faceDirectImage R s :=
  let f := faceMap R h
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let e : f ≫ g = k := faceMap_comp_maximalChartInclusion R s i h
  (Scheme.Modules.pushforward g).map (pushforwardUnitMap f) ≫
    (Scheme.Modules.pushforwardComp f g).hom.app (structureModule (faceScheme R s.val)) ≫
      (Scheme.Modules.pushforwardCongr e).hom.app (structureModule (faceScheme R s.val))

private noncomputable def overlapDirectImageMultiply (c : ToricUnitCocycle R) (ij : MaximalChart × MaximalChart) :
    faceDirectImage R (overlapFace ij.1 ij.2) ⟶ faceDirectImage R (overlapFace ij.1 ij.2) :=
  let s := overlapFace ij.1 ij.2
  let A := CommRingCat.of (ChartRing R s.val)
  let z := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom (c.unit ij.1 ij.2)
  (Scheme.Modules.pushforward (toricFaceInclusion R s)).map (structureModuleIsoOfUnit (faceScheme R s.val) z).hom

private noncomputable def overlapDirectImage (ij : MaximalChart × MaximalChart) : (toricScheme R).Modules :=
  faceDirectImage R (overlapFace ij.1 ij.2)

private noncomputable def cocycleLeftRestriction (ij : MaximalChart × MaximalChart) :
    (∏ᶜ (chartDirectImage R)) ⟶ overlapDirectImage R ij :=
  Pi.π (chartDirectImage R) ij.1 ≫ chartDirectImageRestrict R ij.1 (overlapFace ij.1 ij.2) Finset.inter_subset_left

private noncomputable def cocycleRightRestriction (c : ToricUnitCocycle R) (ij : MaximalChart × MaximalChart) :
    (∏ᶜ (chartDirectImage R)) ⟶ overlapDirectImage R ij :=
  Pi.π (chartDirectImage R) ij.2 ≫ chartDirectImageRestrict R ij.2 (overlapFace ij.1 ij.2) Finset.inter_subset_right ≫
    overlapDirectImageMultiply R c ij

private noncomputable def cocycleRestrictionDifference (c : ToricUnitCocycle R) :
    (∏ᶜ (chartDirectImage R)) ⟶ (∏ᶜ (overlapDirectImage R)) :=
  Pi.lift fun ij => cocycleLeftRestriction R ij - cocycleRightRestriction R c ij

/-- The sheaf of modules specified by the transition equations of a toric cocycle. -/
noncomputable def cocycleGluedModule (c : ToricUnitCocycle R) : (toricScheme R).Modules :=
  kernel (cocycleRestrictionDifference R c)

set_option backward.isDefEq.respectTransparency false in
theorem cocycleGluedModule_compatible (c : ToricUnitCocycle R) (ij : MaximalChart × MaximalChart) :
    kernel.ι (cocycleRestrictionDifference R c) ≫ cocycleLeftRestriction R ij =
      kernel.ι (cocycleRestrictionDifference R c) ≫ cocycleRightRestriction R c ij := by
  let d := cocycleRestrictionDifference R c
  have h : d ≫ Pi.π (overlapDirectImage R) ij = cocycleLeftRestriction R ij - cocycleRightRestriction R c ij :=
    Pi.lift_comp_π _ _
  have hz : kernel.ι d ≫ (cocycleLeftRestriction R ij - cocycleRightRestriction R c ij) = 0 := by
    rw [← h, ← Category.assoc, kernel.condition, zero_comp]
  rw [Preadditive.comp_sub, sub_eq_zero] at hz
  exact hz

private def CocycleSectionFamily (c : ToricUnitCocycle R) (U : (toricScheme R).Opens) :=
  { x : ∀ i, Γ(chartDirectImage R i, U) //
    ∀ ij : MaximalChart × MaximalChart,
      (chartDirectImageRestrict R ij.1 (overlapFace ij.1 ij.2) Finset.inter_subset_left).app U (x ij.1) =
        (overlapDirectImageMultiply R c ij).app U
          ((chartDirectImageRestrict R ij.2 (overlapFace ij.1 ij.2) Finset.inter_subset_right).app U (x ij.2)) }

set_option backward.isDefEq.respectTransparency false in
private theorem cocycleRestrictionDifference_app (c : ToricUnitCocycle R) (U : (toricScheme R).Opens)
    (x : Γ(∏ᶜ (chartDirectImage R), U)) (ij : MaximalChart × MaximalChart) :
    (Pi.π (overlapDirectImage R) ij).app U ((cocycleRestrictionDifference R c).app U x) =
      (chartDirectImageRestrict R ij.1 (overlapFace ij.1 ij.2) Finset.inter_subset_left).app U
        (moduleSectionsProductEquiv U (chartDirectImage R) x ij.1) -
      (overlapDirectImageMultiply R c ij).app U
        ((chartDirectImageRestrict R ij.2 (overlapFace ij.1 ij.2) Finset.inter_subset_right).app U
          (moduleSectionsProductEquiv U (chartDirectImage R) x ij.2)) := by
  have h : cocycleRestrictionDifference R c ≫ Pi.π (overlapDirectImage R) ij =
      cocycleLeftRestriction R ij - cocycleRightRestriction R c ij := by
    exact Pi.lift_comp_π _ _
  simp only [moduleSectionsProductEquiv_apply]
  exact congrArg (fun φ : (∏ᶜ (chartDirectImage R)) ⟶ overlapDirectImage R ij => φ.app U x) h

set_option backward.isDefEq.respectTransparency false in
/-- Sections of the glued module are precisely the chart families satisfying the transitions. -/
noncomputable def cocycleGluedModule_sectionsEquiv (c : ToricUnitCocycle R) (U : (toricScheme R).Opens) :
    Γ(cocycleGluedModule R c, U) ≃ CocycleSectionFamily R c U := by
  let d := cocycleRestrictionDifference R c
  let e := moduleSectionsProductEquiv U (chartDirectImage R)
  refine (moduleSectionsKernelEquiv U d).trans
    { toFun := fun a => ⟨e a.val, ?_⟩
      invFun := fun b => ⟨e.symm b.val, ?_⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val) }
  · intro ij
    have h := cocycleRestrictionDifference_app R c U a.val ij
    change (Pi.π (overlapDirectImage R) ij).app U (d.app U a.val) = _ at h
    rw [a.property, map_zero] at h
    exact sub_eq_zero.mp h.symm
  · apply (moduleSectionsProductEquiv U (overlapDirectImage R)).injective
    funext ij
    rw [moduleSectionsProductEquiv_apply, moduleSectionsProductEquiv_apply, map_zero]
    change (Pi.π (overlapDirectImage R) ij).app U ((cocycleRestrictionDifference R c).app U (e.symm b.val)) = 0
    rw [cocycleRestrictionDifference_app]
    have he : moduleSectionsProductEquiv U (chartDirectImage R) (e.symm b.val) = b.val := e.apply_symm_apply _
    rw [he]
    exact sub_eq_zero.mpr (b.property ij)

end Uniruledness.AppendixA
