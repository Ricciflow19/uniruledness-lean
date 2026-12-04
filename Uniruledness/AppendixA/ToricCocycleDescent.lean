import Uniruledness.AppendixA.ModulePushforwardFactors
import Uniruledness.AppendixA.ModuleSectionLimits
import Uniruledness.AppendixA.ToricFaceIntersections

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

private noncomputable def faceDirectImageRestrict {s t : FanFace} (h : s ≤ t) :
    faceDirectImage R t ⟶ faceDirectImage R s :=
  pushforwardUnitFactor (fanFaceMap R h) (toricFaceInclusion R t) (toricFaceInclusion R s)
    (fanFaceMap_comp_toricFaceInclusion R h)

private noncomputable def chartDirectImageRestrict (i : MaximalChart) (s : FanFace)
    (h : s.val ⊆ chartFacets i) : chartDirectImage R i ⟶ faceDirectImage R s :=
  faceDirectImageRestrict R (show s ≤ maximalFace i from h)

private noncomputable def faceDirectImageMultiply (s : FanFace) (a : (ChartRing R s.val)ˣ) :
    faceDirectImage R s ⟶ faceDirectImage R s :=
  let A := CommRingCat.of (ChartRing R s.val)
  let z := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom a
  (Scheme.Modules.pushforward (toricFaceInclusion R s)).map (structureModuleIsoOfUnit (faceScheme R s.val) z).hom

private noncomputable def overlapDirectImageMultiply (c : ToricUnitCocycle R) (ij : MaximalChart × MaximalChart) :
    faceDirectImage R (overlapFace ij.1 ij.2) ⟶ faceDirectImage R (overlapFace ij.1 ij.2) :=
  faceDirectImageMultiply R (overlapFace ij.1 ij.2) (c.unit ij.1 ij.2)

set_option backward.isDefEq.respectTransparency false in
private theorem faceDirectImageRestrict_comp {s t q : FanFace} (hst : s ≤ t) (htq : t ≤ q) :
    faceDirectImageRestrict R htq ≫ faceDirectImageRestrict R hst = faceDirectImageRestrict R (hst.trans htq) := by
  let e := fanFaceMap R hst
  let f := fanFaceMap R htq
  let g := toricFaceInclusion R q
  let k := toricFaceInclusion R t
  let l := toricFaceInclusion R s
  have hfg : f ≫ g = k := fanFaceMap_comp_toricFaceInclusion R htq
  have hek : e ≫ k = l := fanFaceMap_comp_toricFaceInclusion R hst
  have hp (p : faceScheme R s.val ⟶ faceScheme R q.val) (h₁ : e ≫ f = p) (h₂ : p ≫ g = l) :
      pushforwardUnitFactor f g k hfg ≫ pushforwardUnitFactor e k l hek = pushforwardUnitFactor p g l h₂ := by
    subst p
    exact pushforwardUnitFactor_comp f g k hfg e l hek
  exact hp _ (fanFaceMap_comp R hst htq) (fanFaceMap_comp_toricFaceInclusion R (hst.trans htq))

set_option backward.isDefEq.respectTransparency false in
private theorem faceDirectImageMultiply_mul (s : FanFace) (a b : (ChartRing R s.val)ˣ) :
    faceDirectImageMultiply R s a ≫ faceDirectImageMultiply R s b = faceDirectImageMultiply R s (a * b) := by
  let A := CommRingCat.of (ChartRing R s.val)
  let X := faceScheme R s.val
  let p := (Scheme.ΓSpecIso A).inv.hom
  let F := Scheme.Modules.pushforward (toricFaceInclusion R s)
  change F.map (structureModuleMultiply X (p a)) ≫ F.map (structureModuleMultiply X (p b)) =
    F.map (structureModuleMultiply X (p (↑(a * b : Aˣ))))
  rw [← Functor.map_comp]
  apply congrArg F.map
  apply structureModuleHomScalar_injective X
  rw [structureModuleHomScalar_comp, structureModuleHomScalar_multiply, structureModuleHomScalar_multiply,
    structureModuleHomScalar_multiply, Units.val_mul, map_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem faceDirectImageMultiply_restrict {s t : FanFace} (h : s ≤ t) (a : (ChartRing R t.val)ˣ) :
    faceDirectImageMultiply R t a ≫ faceDirectImageRestrict R h =
      faceDirectImageRestrict R h ≫ faceDirectImageMultiply R s (Units.map (restrictChartRing R h).toMonoidHom a) := by
  let A := CommRingCat.of (ChartRing R t.val)
  let B := CommRingCat.of (ChartRing R s.val)
  let r : A ⟶ B := CommRingCat.ofHom (restrictChartRing R h).toRingHom
  let f := fanFaceMap R h
  let g := toricFaceInclusion R t
  let k := toricFaceInclusion R s
  let he : f ≫ g = k := fanFaceMap_comp_toricFaceInclusion R h
  have ha : f.appTop ((Scheme.ΓSpecIso A).inv a) = (Scheme.ΓSpecIso B).inv (r a) := by
    exact (congrArg (fun p : A ⟶ Γ(Spec B, ⊤) => p a) (Scheme.ΓSpecIso_inv_naturality r)).symm
  change (Scheme.Modules.pushforward g).map (structureModuleMultiply (faceScheme R t.val) ((Scheme.ΓSpecIso A).inv a)) ≫
    pushforwardUnitFactor f g k he = pushforwardUnitFactor f g k he ≫
      (Scheme.Modules.pushforward k).map (structureModuleMultiply (faceScheme R s.val) ((Scheme.ΓSpecIso B).inv (r a)))
  rw [← ha]
  exact pushforwardUnitFactor_multiply f g k he _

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

private def CocyclePairEquation (c : ToricUnitCocycle R) (U : (toricScheme R).Opens) (i j : MaximalChart)
    (x : Γ(chartDirectImage R i, U)) (y : Γ(chartDirectImage R j, U)) : Prop :=
  (chartDirectImageRestrict R i (overlapFace i j) Finset.inter_subset_left).app U x =
    (overlapDirectImageMultiply R c (i, j)).app U
      ((chartDirectImageRestrict R j (overlapFace i j) Finset.inter_subset_right).app U y)

private def CocycleSectionFamily (c : ToricUnitCocycle R) (U : (toricScheme R).Opens) :=
  { x : ∀ i, Γ(chartDirectImage R i, U) //
    ∀ ij : MaximalChart × MaximalChart, CocyclePairEquation R c U ij.1 ij.2 (x ij.1) (x ij.2) }

set_option backward.isDefEq.respectTransparency false in
private theorem cocyclePairEquation_restrict (c : ToricUnitCocycle R) (U : (toricScheme R).Opens)
    (i j : MaximalChart) (s : FanFace) (hs : s ≤ overlapFace i j)
    (x : Γ(chartDirectImage R i, U)) (y : Γ(chartDirectImage R j, U))
    (h : CocyclePairEquation R c U i j x y) :
    (chartDirectImageRestrict R i s (hs.trans Finset.inter_subset_left)).app U x =
      (faceDirectImageMultiply R s (Units.map (restrictChartRing R hs).toMonoidHom (c.unit i j))).app U
        ((chartDirectImageRestrict R j s (hs.trans Finset.inter_subset_right)).app U y) := by
  let t := overlapFace i j
  let α := chartDirectImageRestrict R i t Finset.inter_subset_left
  let β := chartDirectImageRestrict R j t Finset.inter_subset_right
  let ρ := faceDirectImageRestrict R hs
  let μ := overlapDirectImageMultiply R c (i, j)
  let μ' := faceDirectImageMultiply R s (Units.map (restrictChartRing R hs).toMonoidHom (c.unit i j))
  have hα : α ≫ ρ = chartDirectImageRestrict R i s (hs.trans Finset.inter_subset_left) :=
    faceDirectImageRestrict_comp R hs (show t ≤ maximalFace i from Finset.inter_subset_left)
  have hβ : β ≫ ρ = chartDirectImageRestrict R j s (hs.trans Finset.inter_subset_right) :=
    faceDirectImageRestrict_comp R hs (show t ≤ maximalFace j from Finset.inter_subset_right)
  have hμ : μ ≫ ρ = ρ ≫ μ' := faceDirectImageMultiply_restrict R hs (c.unit i j)
  calc
    _ = ρ.app U (α.app U x) := congrArg (fun p => p.app U x) hα.symm
    _ = ρ.app U (μ.app U (β.app U y)) := congrArg (ρ.app U) h
    _ = μ'.app U (ρ.app U (β.app U y)) := congrArg (fun p => p.app U (β.app U y)) hμ
    _ = _ := congrArg (fun p => μ'.app U (p.app U y)) hβ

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

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

set_option backward.isDefEq.respectTransparency false in
private theorem chartDirectImageRestrict_app_isIso (i j : MaximalChart)
    (U : (toricScheme R).Opens) (hU : U ≤ (maximalChartInclusion R i).opensRange) :
    IsIso ((chartDirectImageRestrict R j (overlapFace i j) Finset.inter_subset_right).app U) := by
  let s := overlapFace i j
  let f := fanFaceMap R (show s ≤ maximalFace j from Finset.inter_subset_right)
  let g := maximalChartInclusion R j
  let k := toricFaceInclusion R s
  let h : f ≫ g = k := faceMap_comp_maximalChartInclusion R s j Finset.inter_subset_right
  change IsIso ((pushforwardUnitFactor f g k h).app U)
  apply pushforwardUnitFactor_app_isIso
  have hr : f.opensRange = g ⁻¹ᵁ (maximalChartInclusion R i).opensRange :=
    fanFaceMap_intersection_opensRange R (maximalFace i) (maximalFace j)
  rw [hr]
  exact g.preimage_mono hU

set_option backward.isDefEq.respectTransparency false in
private theorem overlapDirectImageMultiply_isIso (c : ToricUnitCocycle R) (ij : MaximalChart × MaximalChart) :
    IsIso (overlapDirectImageMultiply R c ij) := by
  unfold overlapDirectImageMultiply faceDirectImageMultiply
  infer_instance

/-- Over an open contained in chart `i`, the `i` component determines a compatible family. -/
theorem cocycleSectionFamily_component_injective (c : ToricUnitCocycle R) (i : MaximalChart)
    (U : (toricScheme R).Opens) (hU : U ≤ (maximalChartInclusion R i).opensRange) :
    Function.Injective (fun x : CocycleSectionFamily R c U => x.val i) := by
  intro x y hxy
  apply Subtype.ext
  funext j
  let m := overlapDirectImageMultiply R c (i, j)
  let b := chartDirectImageRestrict R j (overlapFace i j) Finset.inter_subset_right
  let a := chartDirectImageRestrict R i (overlapFace i j) Finset.inter_subset_left
  let _ := overlapDirectImageMultiply_isIso R c (i, j)
  let _ : IsIso (b.app U) := chartDirectImageRestrict_app_isIso R i j U hU
  apply (ConcreteCategory.bijective_of_isIso (b.app U)).injective
  apply (ConcreteCategory.bijective_of_isIso (m.app U)).injective
  exact (x.property (i, j)).symm.trans ((congrArg (a.app U) hxy).trans (y.property (i, j)))

end Uniruledness.AppendixA
