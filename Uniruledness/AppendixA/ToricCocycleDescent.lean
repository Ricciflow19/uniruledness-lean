import Uniruledness.AppendixA.ModulePushforwardFactors
import Uniruledness.AppendixA.ModuleSectionLimits
import Uniruledness.AppendixA.ToricFaceIntersections
import Uniruledness.AppendixA.ToricFrameCocycle
import Uniruledness.AppendixA.CocycleSections
import Uniruledness.AppendixA.ModuleGlobalFrames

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
  exact pushforwardUnitFactor_comp f g k hfg e l hek _
    (fanFaceMap_comp R hst htq) (fanFaceMap_comp_toricFaceInclusion R (hst.trans htq))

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
private theorem cocyclePairEquation_restricted_iff (c : ToricUnitCocycle R) (U : (toricScheme R).Opens)
    (i j : MaximalChart) (s : FanFace) (hs : s ≤ overlapFace i j)
    (x : Γ(chartDirectImage R i, U)) (y : Γ(chartDirectImage R j, U)) :
    (faceDirectImageRestrict R hs).app U
      ((chartDirectImageRestrict R i (overlapFace i j) Finset.inter_subset_left).app U x) =
      (faceDirectImageRestrict R hs).app U ((overlapDirectImageMultiply R c (i, j)).app U
        ((chartDirectImageRestrict R j (overlapFace i j) Finset.inter_subset_right).app U y)) ↔
    (chartDirectImageRestrict R i s ((show s.val ⊆ chartOverlap i j from hs).trans Finset.inter_subset_left)).app U x =
      (faceDirectImageMultiply R s (Units.map (restrictChartRing R hs).toMonoidHom (c.unit i j))).app U
        ((chartDirectImageRestrict R j s ((show s.val ⊆ chartOverlap i j from hs).trans Finset.inter_subset_right)).app U y) := by
  let t := overlapFace i j
  let hsi : s.val ⊆ chartFacets i := (show s.val ⊆ chartOverlap i j from hs).trans Finset.inter_subset_left
  let hsj : s.val ⊆ chartFacets j := (show s.val ⊆ chartOverlap i j from hs).trans Finset.inter_subset_right
  let α := chartDirectImageRestrict R i t Finset.inter_subset_left
  let β := chartDirectImageRestrict R j t Finset.inter_subset_right
  let ρ := faceDirectImageRestrict R hs
  let μ := overlapDirectImageMultiply R c (i, j)
  let μ' := faceDirectImageMultiply R s (Units.map (restrictChartRing R hs).toMonoidHom (c.unit i j))
  have hα : α ≫ ρ = chartDirectImageRestrict R i s hsi :=
    faceDirectImageRestrict_comp R hs (show t ≤ maximalFace i from Finset.inter_subset_left)
  have hβ : β ≫ ρ = chartDirectImageRestrict R j s hsj :=
    faceDirectImageRestrict_comp R hs (show t ≤ maximalFace j from Finset.inter_subset_right)
  have hμ : μ ≫ ρ = ρ ≫ μ' := faceDirectImageMultiply_restrict R hs (c.unit i j)
  have hleft : ρ.app U (α.app U x) = (chartDirectImageRestrict R i s hsi).app U x :=
    congrArg (fun p => p.app U x) hα
  have hright : ρ.app U (μ.app U (β.app U y)) = μ'.app U
      ((chartDirectImageRestrict R j s hsj).app U y) :=
    (congrArg (fun p => p.app U (β.app U y)) hμ).trans (congrArg (fun p => μ'.app U (p.app U y)) hβ)
  change ρ.app U (α.app U x) = ρ.app U (μ.app U (β.app U y)) ↔ _
  rw [hleft, hright]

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

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

set_option backward.isDefEq.respectTransparency false in
private theorem faceDirectImageRestrict_intersection_isIso (s t : FanFace)
    (U : (toricScheme R).Opens) (hU : U ≤ (toricFaceInclusion R s).opensRange) :
    IsIso ((faceDirectImageRestrict R
      (show fanFaceIntersection s t ≤ t from Finset.inter_subset_right)).app U) := by
  unfold faceDirectImageRestrict
  apply pushforwardUnitFactor_app_isIso
  rw [fanFaceMap_intersection_opensRange]
  exact (toricFaceInclusion R t).preimage_mono hU

set_option backward.isDefEq.respectTransparency false in
private theorem chartDirectImageRestrict_app_isIso (i j : MaximalChart)
    (U : (toricScheme R).Opens) (hU : U ≤ (maximalChartInclusion R i).opensRange) :
    IsIso ((chartDirectImageRestrict R j (overlapFace i j) Finset.inter_subset_right).app U) :=
  faceDirectImageRestrict_intersection_isIso R (maximalFace i) (maximalFace j) U hU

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

private theorem cocycleUnit_self (c : ToricUnitCocycle R) (i : MaximalChart) : c.unit i i = 1 := by
  have hid (z : (ChartRing R (chartOverlap i i))ˣ) :
      restrictOverlapUnit R Finset.inter_subset_left Finset.inter_subset_left z = z := by
    apply Units.ext
    change restrictChartRing R (Finset.Subset.rfl : chartOverlap i i ⊆ chartOverlap i i)
      (z : ChartRing R (chartOverlap i i)) = z
    rw [restrictChartRing_id]
    rfl
  have hh := c.cocycle i i i (s := chartOverlap i i)
    Finset.inter_subset_left Finset.inter_subset_left Finset.inter_subset_left
  simp only [hid] at hh
  exact mul_right_cancel (hh.trans (one_mul _).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem faceDirectImageMultiply_one (s : FanFace) : faceDirectImageMultiply R s 1 = 𝟙 _ := by
  let F := Scheme.Modules.pushforward (toricFaceInclusion R s)
  let p := (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R s.val))).inv
  change F.map (structureModuleMultiply (faceScheme R s.val) (p 1)) = 𝟙 _
  rw [map_one, ← F.map_id]
  apply congrArg F.map
  apply structureModuleHomScalar_injective
  rw [structureModuleHomScalar_multiply, structureModuleHomScalar_id]

set_option backward.isDefEq.respectTransparency false in
private theorem cocycleSectionFamily_component_surjective (c : ToricUnitCocycle R) (i : MaximalChart)
    (U : (toricScheme R).Opens) (hU : U ≤ (maximalChartInclusion R i).opensRange) :
    Function.Surjective (fun x : CocycleSectionFamily R c U => x.val i) := by
  intro x
  let α (j : MaximalChart) := chartDirectImageRestrict R i (overlapFace i j) Finset.inter_subset_left
  let β (j : MaximalChart) := chartDirectImageRestrict R j (overlapFace i j) Finset.inter_subset_right
  let μ (j : MaximalChart) := overlapDirectImageMultiply R c (i, j)
  let _ (j : MaximalChart) : IsIso ((β j).app U) := chartDirectImageRestrict_app_isIso R i j U hU
  let _ (j : MaximalChart) : IsIso (μ j) := overlapDirectImageMultiply_isIso R c (i, j)
  let y (j : MaximalChart) : Γ(chartDirectImage R j, U) :=
    inv ((β j).app U) (inv ((μ j).app U) ((α j).app U x))
  have hy (j : MaximalChart) : CocyclePairEquation R c U i j x (y j) := by
    change (α j).app U x = (μ j).app U ((β j).app U (inv ((β j).app U) (inv ((μ j).app U) ((α j).app U x))))
    exact ((asIso ((μ j).app U)).inv_hom_id_apply _).symm.trans
      (congrArg ((μ j).app U) ((asIso ((β j).app U)).inv_hom_id_apply _).symm)
  have hc (j k : MaximalChart) : CocyclePairEquation R c U j k (y j) (y k) := by
    let s := fanFaceIntersection (maximalFace i) (overlapFace j k)
    let hi : s.val ⊆ chartFacets i := Finset.inter_subset_left
    let hj : s.val ⊆ chartFacets j := Finset.inter_subset_right.trans Finset.inter_subset_left
    let hk : s.val ⊆ chartFacets k := Finset.inter_subset_right.trans Finset.inter_subset_right
    let hij : s ≤ overlapFace i j := Finset.subset_inter hi hj
    let hik : s ≤ overlapFace i k := Finset.subset_inter hi hk
    let hjk : s ≤ overlapFace j k := Finset.inter_subset_right
    let uij := restrictOverlapUnit R hi hj (c.unit i j)
    let uik := restrictOverlapUnit R hi hk (c.unit i k)
    let ujk := restrictOverlapUnit R hj hk (c.unit j k)
    let μij := faceDirectImageMultiply R s uij
    let μik := faceDirectImageMultiply R s uik
    let μjk := faceDirectImageMultiply R s ujk
    let xi := (chartDirectImageRestrict R i s hi).app U x
    let xj := (chartDirectImageRestrict R j s hj).app U (y j)
    let xk := (chartDirectImageRestrict R k s hk).app U (y k)
    have eqij : xi = μij.app U xj := (cocyclePairEquation_restricted_iff R c U i j s hij x (y j)).mp
      (congrArg ((faceDirectImageRestrict R hij).app U) (hy j))
    have eqik : xi = μik.app U xk := (cocyclePairEquation_restricted_iff R c U i k s hik x (y k)).mp
      (congrArg ((faceDirectImageRestrict R hik).app U) (hy k))
    have hmul : μjk ≫ μij = μik := (faceDirectImageMultiply_mul R s ujk uij).trans <|
      congrArg (faceDirectImageMultiply R s) ((mul_comm _ _).trans (c.cocycle i j k hi hj hk))
    let _ : IsIso μij := by unfold μij faceDirectImageMultiply; infer_instance
    have eqjk : xj = μjk.app U xk := by
      apply (ConcreteCategory.bijective_of_isIso (μij.app U)).injective
      exact eqij.symm.trans (eqik.trans (congrArg (fun φ => φ.app U xk) hmul).symm)
    let ρ := faceDirectImageRestrict R hjk
    let _ : IsIso (ρ.app U) := faceDirectImageRestrict_intersection_isIso R (maximalFace i) (overlapFace j k) U hU
    exact (ConcreteCategory.bijective_of_isIso (ρ.app U)).injective
      ((cocyclePairEquation_restricted_iff R c U j k s hjk (y j) (y k)).mpr eqjk)
  refine ⟨⟨y, fun ij => hc ij.1 ij.2⟩, ?_⟩
  have hi := hy i
  change (β i).app U x = (μ i).app U ((β i).app U (y i)) at hi
  have hμ : μ i = 𝟙 _ := by
    dsimp only [μ, overlapDirectImageMultiply]
    rw [cocycleUnit_self, faceDirectImageMultiply_one]
  rw [hμ, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hi
  exact ((ConcreteCategory.bijective_of_isIso ((β i).app U)).injective hi).symm

private noncomputable def cocycleChartProjection (c : ToricUnitCocycle R) (i : MaximalChart) :
    cocycleGluedModule R c ⟶ chartDirectImage R i :=
  kernel.ι (cocycleRestrictionDifference R c) ≫ Pi.π (chartDirectImage R) i

set_option backward.isDefEq.respectTransparency false in
private theorem cocycleChartProjection_app (c : ToricUnitCocycle R) (i : MaximalChart)
    (U : (toricScheme R).Opens) (x : Γ(cocycleGluedModule R c, U)) :
    (cocycleChartProjection R c i).app U x = (cocycleGluedModule_sectionsEquiv R c U x).val i := by
  change (cocycleChartProjection R c i).app U x = moduleSectionsProductEquiv U (chartDirectImage R)
    (moduleSectionsKernelEquiv U (cocycleRestrictionDifference R c) x).val i
  rw [moduleSectionsProductEquiv_apply, moduleSectionsKernelEquiv_apply]
  rfl

/-- The projection to the `i` component restricts to a frame on chart `i`. -/
noncomputable def cocycleGluedModuleChartMap (c : ToricUnitCocycle R) (i : MaximalChart) :
    (cocycleGluedModule R c).restrict (maximalChartInclusion R i) ⟶
      structureModule (faceScheme R (chartFacets i)) :=
  let f := maximalChartInclusion R i
  (Scheme.Modules.restrictFunctor f).map (cocycleChartProjection R c i) ≫
    (Scheme.Modules.restrictFunctorAdjCounitIso f).hom.app (structureModule (faceScheme R (chartFacets i)))

set_option backward.isDefEq.respectTransparency false in
theorem cocycleGluedModuleChartMap_isIso (c : ToricUnitCocycle R) (i : MaximalChart) :
    IsIso (cocycleGluedModuleChartMap R c i) := by
  let f := maximalChartInclusion R i
  let p := cocycleChartProjection R c i
  let _ : IsIso ((Scheme.Modules.restrictFunctor f).map p) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    let U := f ''ᵁ V
    have hU : U ≤ f.opensRange := Set.image_subset_range _ _
    change IsIso (p.app U)
    have hb : Function.Bijective ((p.app U).hom) := by
      have ha : Function.Bijective (fun x : CocycleSectionFamily R c U => x.val i) :=
        ⟨cocycleSectionFamily_component_injective R c i U hU,
          cocycleSectionFamily_component_surjective R c i U hU⟩
      convert ha.comp (cocycleGluedModule_sectionsEquiv R c U).bijective using 1
      funext x
      exact cocycleChartProjection_app R c i U x
    let _ : IsIso ((forget AddCommGrpCat.{u}).map (p.app U)) := (isIso_iff_bijective _).mpr hb
    exact isIso_of_reflects_iso (p.app U) (forget AddCommGrpCat.{u})
  unfold cocycleGluedModuleChartMap
  infer_instance

/-- The glued module has a specified frame on each maximal chart. -/
noncomputable def cocycleGluedModuleChartFrames (c : ToricUnitCocycle R) :
    MaximalChartFrames R (cocycleGluedModule R c) := fun i => by
  letI := cocycleGluedModuleChartMap_isIso R c i
  exact asIso (cocycleGluedModuleChartMap R c i)

/-- A toric unit cocycle is determined by its transition units. -/
theorem toricUnitCocycle_ext {c d : ToricUnitCocycle R}
    (h : ∀ i j, c.unit i j = d.unit i j) : c = d := by
  have hu : c.unit = d.unit := funext fun i => funext (h i)
  cases c
  cases d
  congr

set_option backward.isDefEq.respectTransparency false in
private theorem cocycleGluedModule_faceFrame (c : ToricUnitCocycle R) (i : MaximalChart)
    (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    (restrictChartFrame R (cocycleGluedModuleChartFrames R c) i s hi).hom =
      (Scheme.Modules.restrictFunctor (toricFaceInclusion R s)).map
        (cocycleChartProjection R c i ≫ chartDirectImageRestrict R i s hi) ≫
      (Scheme.Modules.restrictAdjunction (toricFaceInclusion R s)).counit.app
        (structureModule (faceScheme R s.val)) := by
  let f := faceMap R hi
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  exact (pushforwardUnitFactor_restrict_counit f g k (faceMap_comp_maximalChartInclusion R s i hi)
    (cocycleChartProjection R c i)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem cocycleGluedModule_faceFrame_transition (c : ToricUnitCocycle R) (i j : MaximalChart) :
    (restrictChartFrame R (cocycleGluedModuleChartFrames R c) j (overlapFace i j)
        Finset.inter_subset_right).hom ≫
      (structureModuleIsoOfUnit (faceScheme R (chartOverlap i j))
        (Units.map (Scheme.ΓSpecIso _).inv.hom.toMonoidHom (c.unit i j))).hom =
    (restrictChartFrame R (cocycleGluedModuleChartFrames R c) i (overlapFace i j)
        Finset.inter_subset_left).hom := by
  let s := overlapFace i j
  let k := toricFaceInclusion R s
  let T := structureModule (faceScheme R s.val)
  let A := CommRingCat.of (ChartRing R s.val)
  let a := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom (c.unit i j)
  let m := (structureModuleIsoOfUnit (faceScheme R s.val) a).hom
  let F := Scheme.Modules.restrictFunctor k
  let G := Scheme.Modules.pushforward k
  let ε := (Scheme.Modules.restrictAdjunction k).counit
  let L := cocycleChartProjection R c i ≫ chartDirectImageRestrict R i s Finset.inter_subset_left
  let Q := cocycleChartProjection R c j ≫ chartDirectImageRestrict R j s Finset.inter_subset_right
  have h : L = Q ≫ G.map m := by
    simpa only [L, Q, m, a, A, G, k, s, Category.assoc, cocycleChartProjection, cocycleLeftRestriction,
      cocycleRightRestriction, overlapDirectImageMultiply, faceDirectImageMultiply] using
      cocycleGluedModule_compatible R c (i, j)
  rw [cocycleGluedModule_faceFrame, cocycleGluedModule_faceFrame]
  change (F.map Q ≫ ε.app T) ≫ m = F.map L ≫ ε.app T
  have hε : F.map (G.map m) ≫ ε.app T = ε.app T ≫ m := ε.naturality m
  rw [Category.assoc, ← hε]
  rw [← F.map_comp_assoc, ← h]

set_option backward.isDefEq.respectTransparency false in
/-- The frames of the glued module recover the prescribed transition units. -/
theorem cocycleGluedModuleChartFrames_cocycle (c : ToricUnitCocycle R) :
    maximalChartFramesCocycle R (cocycleGluedModuleChartFrames R c) = c := by
  refine toricUnitCocycle_ext R ?_
  intro i j
  rw [maximalChartFramesCocycle_unit_eq_changeFrame]
  let s := overlapFace i j
  let F := cocycleGluedModuleChartFrames R c
  let E := restrictChartFrame R F i s Finset.inter_subset_left
  let D := restrictChartFrame R F j s Finset.inter_subset_right
  let A := CommRingCat.of (ChartRing R s.val)
  let a := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom (c.unit i j)
  let m := structureModuleIsoOfUnit (faceScheme R s.val) a
  have he : D.symm ≪≫ E = m := by
    apply Iso.ext
    change D.inv ≫ E.hom = m.hom
    rw [← cocycleGluedModule_faceFrame_transition R c i j]
    change D.inv ≫ (D.hom ≫ m.hom) = m.hom
    simp only [Iso.inv_hom_id_assoc]
  change specStructureModuleIsoUnit (D.symm ≪≫ E) = c.unit i j
  rw [he]
  apply Units.ext
  change (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A)
    (structureModuleMultiply (Spec A) ((Scheme.ΓSpecIso A).inv (c.unit i j : A)))) = (c.unit i j : A)
  rw [structureModuleHomScalar_multiply]
  exact (Scheme.ΓSpecIso A).inv_hom_id_apply (c.unit i j : A)

set_option backward.isDefEq.respectTransparency false in
/-- The module with these frames maps to the kernel of their transition equations. -/
noncomputable def maximalChartFrames_toGluedModule {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) :
    M ⟶ cocycleGluedModule R (maximalChartFramesCocycle R frames) := by
  let c := maximalChartFramesCocycle R frames
  let p (i : MaximalChart) : M ⟶ chartDirectImage R i :=
    (Scheme.Modules.restrictAdjunction (maximalChartInclusion R i)).homEquiv _ _ (frames i).hom
  let q := Pi.lift p
  refine kernel.lift (cocycleRestrictionDifference R c) q ?_
  apply Limits.Pi.hom_ext
  intro ij
  rcases ij with ⟨i, j⟩
  unfold cocycleRestrictionDifference
  rw [Category.assoc, Pi.lift_comp_π, zero_comp, Preadditive.comp_sub, sub_eq_zero]
  simp only [cocycleLeftRestriction, cocycleRightRestriction, Pi.lift_comp_π_assoc, q]
  let s := overlapFace i j
  let k := toricFaceInclusion R s
  let T := structureModule (faceScheme R s.val)
  let A := CommRingCat.of (ChartRing R s.val)
  let a := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom (c.unit i j)
  let m := (structureModuleIsoOfUnit (faceScheme R s.val) a).hom
  let adj := Scheme.Modules.restrictAdjunction k
  let e := adj.homEquiv M T
  let E := restrictChartFrame R frames i s Finset.inter_subset_left
  let D := restrictChartFrame R frames j s Finset.inter_subset_right
  let L := p i ≫ chartDirectImageRestrict R i s Finset.inter_subset_left
  let Q := p j ≫ chartDirectImageRestrict R j s Finset.inter_subset_right
  change L = Q ≫ (Scheme.Modules.pushforward k).map m
  have hp (l : MaximalChart) (hl : s.val ⊆ chartFacets l) :
      e.symm (p l ≫ chartDirectImageRestrict R l s hl) = (restrictChartFrame R frames l s hl).hom := by
    let f := faceMap R hl
    let g := maximalChartInclusion R l
    let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets l ⊆ _) hl
    let h := faceMap_comp_maximalChartInclusion R s l hl
    change ((Scheme.Modules.restrictAdjunction k).homEquiv M T).symm _ = _
    rw [Adjunction.homEquiv_counit]
    change (Scheme.Modules.restrictFunctor k).map (p l ≫ pushforwardUnitFactor f g k h) ≫
      (Scheme.Modules.restrictAdjunction k).counit.app T = _
    rw [pushforwardUnitFactor_restrict_counit f g k h (p l)]
    have heq : (Scheme.Modules.restrictFunctor g).map (p l) ≫
        (Scheme.Modules.restrictAdjunction g).counit.app _ = (frames l).hom := by
      simpa only [Adjunction.homEquiv_counit] using
        ((Scheme.Modules.restrictAdjunction g).homEquiv _ _).symm_apply_apply (frames l).hom
    change ((restrictionFactorization f g k h M).hom ≫
      (Scheme.Modules.restrictFunctor f).map (((Scheme.Modules.restrictFunctor g).map (p l)) ≫
        (Scheme.Modules.restrictAdjunction g).counit.app _) ≫ (Scheme.Modules.restrictUnitIso f).hom) = _
    rw [heq]
    rfl
  apply e.symm.injective
  rw [show e.symm L = E.hom from hp i _, show e.symm (Q ≫ (Scheme.Modules.pushforward k).map m) =
    e.symm Q ≫ m from adj.homEquiv_naturality_right_symm Q m, show e.symm Q = D.hom from hp j _]
  have hm : m = (D.symm ≪≫ E).hom := by
    apply structureModuleHomScalar_injective (Spec A)
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective
    change (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A)
      (structureModuleMultiply (Spec A) ((Scheme.ΓSpecIso A).inv (c.unit i j : A)))) =
      (specStructureModuleIsoUnit (D.symm ≪≫ E) : A)
    rw [structureModuleHomScalar_multiply]
    rw [Iso.inv_hom_id_apply, maximalChartFramesCocycle_unit_eq_changeFrame]
  rw [hm]
  change E.hom = D.hom ≫ (D.inv ≫ E.hom)
  simp only [Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A chart-trivialized module is recovered by gluing its transition functions. -/
theorem maximalChartFrames_toGluedModule_isIso {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) : IsIso (maximalChartFrames_toGluedModule R frames) := by
  let c := maximalChartFramesCocycle R frames
  let φ := maximalChartFrames_toGluedModule R frames
  apply schemeModule_isIso_of_openCover (maximalChartCover R) φ
  intro i
  let f := maximalChartInclusion R i
  let A := structureModule (faceScheme R (chartFacets i))
  let adj := Scheme.Modules.restrictAdjunction f
  let F := Scheme.Modules.restrictFunctor f
  let ψ := cocycleGluedModuleChartMap R c i
  have h : φ ≫ cocycleChartProjection R c i = adj.homEquiv M A (frames i).hom := by
    change maximalChartFrames_toGluedModule R frames ≫
      cocycleChartProjection R (maximalChartFramesCocycle R frames) i = _
    rw [maximalChartFrames_toGluedModule, cocycleChartProjection, kernel.lift_ι_assoc, Pi.lift_comp_π]
  have hψ : F.map φ ≫ ψ = (frames i).hom := by
    change F.map φ ≫ F.map (cocycleChartProjection R c i) ≫ adj.counit.app A = _
    rw [← F.map_comp_assoc, h]
    simpa only [Adjunction.homEquiv_counit] using (adj.homEquiv M A).symm_apply_apply (frames i).hom
  let _ : IsIso ψ := cocycleGluedModuleChartMap_isIso R c i
  let _ : IsIso (F.map φ ≫ ψ) := hψ.symm ▸ inferInstanceAs (IsIso (frames i).hom)
  exact IsIso.of_isIso_comp_right (F.map φ) ψ

/-- One recovers a chart-trivialized module from its cocycle. -/
noncomputable def maximalChartFrames_isoGluedModule {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) : M ≅ cocycleGluedModule R (maximalChartFramesCocycle R frames) := by
  letI := maximalChartFrames_toGluedModule_isIso R frames
  exact asIso (maximalChartFrames_toGluedModule R frames)

private noncomputable def chartScalarAutomorphism (i : MaximalChart) (b : Rˣ) :
    structureModule (faceScheme R (chartFacets i)) ≅ structureModule (faceScheme R (chartFacets i)) :=
  specStructureModuleIsoOfUnit (A := CommRingCat.of (ChartRing R (chartFacets i)))
    (chartMonomialUnit R ⟨b, 0, by simp⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem chartScalarAutomorphism_restrict (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    (b : Rˣ) :
    letI : IsOpenImmersion (faceMap R hi) := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
    specStructureModuleIsoUnit (structureModuleIsoRestrict (faceMap R hi) (chartScalarAutomorphism R i b)) =
      chartMonomialUnit R ⟨b, 0, by simp⟩ := by
  let A := CommRingCat.of (ChartRing R (chartFacets i))
  let B := CommRingCat.of (ChartRing R s.val)
  let r : A ⟶ B := CommRingCat.ofHom (restrictChartRing R hi).toRingHom
  let _ : IsOpenImmersion (Spec.map r) := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  change specStructureModuleIsoUnit (structureModuleIsoRestrict (Spec.map r) (chartScalarAutomorphism R i b)) = _
  rw [specStructureModuleIsoUnit_restrict, chartScalarAutomorphism, specStructureModuleIsoUnit_ofUnit]
  exact chartMonomialUnit_restrict R hi _

private noncomputable def rescaleChartFrames {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (a : MaximalChart → Rˣ) : MaximalChartFrames R M :=
  fun i => frames i ≪≫ chartScalarAutomorphism R i (a i)

set_option backward.isDefEq.respectTransparency false in
private theorem restrictChartFrame_rescale {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (a : MaximalChart → Rˣ)
    (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    letI : IsOpenImmersion (faceMap R hi) := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
    restrictChartFrame R (rescaleChartFrames R frames a) i s hi =
      restrictChartFrame R frames i s hi ≪≫
        structureModuleIsoRestrict (faceMap R hi) (chartScalarAutomorphism R i (a i)) := by
  let f := faceMap R hi
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) hi
  let g := maximalChartInclusion R i
  let k := toricFaceInclusion R s
  let e := restrictionFactorization f g k (faceMap_comp_maximalChartInclusion R s i hi) M
  let d := chartScalarAutomorphism R i (a i)
  change e ≪≫ restrictFrame f (frames i ≪≫ d) =
    (e ≪≫ restrictFrame f (frames i)) ≪≫ structureModuleIsoRestrict f d
  rw [restrictFrame_postcomp, Iso.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem maximalChartFramesCocycle_rescale {M : (toricScheme R).Modules}
    (frames : MaximalChartFrames R M) (a : MaximalChart → Rˣ) (i j : MaximalChart) :
    (maximalChartFramesCocycle R (rescaleChartFrames R frames a)).unit i j =
      chartMonomialUnit R ⟨a i / a j, 0, by simp⟩ * (maximalChartFramesCocycle R frames).unit i j := by
  let s := overlapFace i j
  let e := restrictChartFrame R frames i s Finset.inter_subset_left
  let d := restrictChartFrame R frames j s Finset.inter_subset_right
  let f := faceMap R (show s.val ⊆ chartFacets i from Finset.inter_subset_left)
  let g := faceMap R (show s.val ⊆ chartFacets j from Finset.inter_subset_right)
  let _ : IsOpenImmersion f :=
    faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) Finset.inter_subset_left
  let _ : IsOpenImmersion g :=
    faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets j ⊆ _) Finset.inter_subset_right
  let E := structureModuleIsoRestrict f (chartScalarAutomorphism R i (a i))
  let D := structureModuleIsoRestrict g (chartScalarAutomorphism R j (a j))
  let constUnit (b : Rˣ) : (ChartRing R s.val)ˣ := chartMonomialUnit R ⟨b, 0, by simp⟩
  have hE : specStructureModuleIsoUnit E = constUnit (a i) :=
    chartScalarAutomorphism_restrict R i s Finset.inter_subset_left (a i)
  have hD : specStructureModuleIsoUnit D = constUnit (a j) :=
    chartScalarAutomorphism_restrict R j s Finset.inter_subset_right (a j)
  rw [maximalChartFramesCocycle_unit_eq_changeFrame, maximalChartFramesCocycle_unit_eq_changeFrame,
    restrictChartFrame_rescale, restrictChartFrame_rescale]
  change specStructureModuleIsoUnit ((d ≪≫ D).symm ≪≫ (e ≪≫ E)) =
    constUnit (a i / a j) * specStructureModuleIsoUnit (d.symm ≪≫ e)
  rw [Iso.trans_symm, Iso.trans_assoc, ← Iso.trans_assoc d.symm e E,
    specStructureModuleIsoUnit_trans, specStructureModuleIsoUnit_symm, specStructureModuleIsoUnit_trans, hD, hE]
  have hmul : (constUnit (a j))⁻¹ * constUnit (a i) = constUnit (a i / a j) := by
    have h (b : Rˣ) : constUnit b = Units.map (algebraMap R (ChartRing R s.val)).toMonoidHom b :=
      Units.ext (chartMonomialUnit_zero_exponent b s.val)
    rw [h, h, h, ← map_inv, ← map_mul, div_eq_mul_inv, mul_comm]
  rw [← hmul]
  ac_rfl

/-- Chart-trivialized modules with the same Cartier coordinates are isomorphic. -/
theorem maximalChartFrames_iso_of_coordinates [IsDomain R] {M N : (toricScheme R).Modules}
    (framesM : MaximalChartFrames R M) (framesN : MaximalChartFrames R N)
    (h : (maximalChartFramesCocycle R framesM).coordinates =
         (maximalChartFramesCocycle R framesN).coordinates) : Nonempty (M ≅ N) := by
  let c := maximalChartFramesCocycle R framesM
  let d := maximalChartFramesCocycle R framesN
  obtain ⟨a, ha⟩ := (c.scalarGauge_iff_coordinates d).mpr h
  let frames := rescaleChartFrames R framesN a
  have hc : c = maximalChartFramesCocycle R frames := by
    apply toricUnitCocycle_ext R
    intro i j
    exact (ha i j).trans (maximalChartFramesCocycle_rescale R framesN a i j).symm
  exact ⟨maximalChartFrames_isoGluedModule R framesM ≪≫
    eqToIso (congrArg (cocycleGluedModule R) hc) ≪≫ (maximalChartFrames_isoGluedModule R frames).symm⟩

end Uniruledness.AppendixA
