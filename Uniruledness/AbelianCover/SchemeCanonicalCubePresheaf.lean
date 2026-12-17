import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Uniruledness.AbelianCover.ExteriorPowerSemilinear
import Uniruledness.AbelianCover.SchemeRelativeCotangentSheaf

/-!
# The relative canonical cube as a module sheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing
open scoped TensorProduct

universe u

noncomputable section

variable {X : Scheme.{u}}

private abbrev schemeSectionExteriorPower
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ) (U : X.Opensᵒᵖ) :=
  ⋀[X.presheaf.obj U]^n (M.obj U)

private abbrev schemeExteriorPowerPresheafSemilinearMap
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ)
    {U V : X.Opensᵒᵖ} (j : U ⟶ V) :
    schemeSectionExteriorPower M n U →ₛₗ[(X.presheaf.map j).hom] schemeSectionExteriorPower M n V :=
  exteriorPowerSemilinearMap (R := X.presheaf.obj U) (S := X.presheaf.obj V) n (M.restrictₛₗ j)

private theorem schemeExteriorPowerPresheafSemilinearMap_wedge
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ)
    {U V : X.Opensᵒᵖ} (j : U ⟶ V) (x : Fin n → M.obj U) :
    schemeExteriorPowerPresheafSemilinearMap M n j (exteriorPower.ιMulti (X.presheaf.obj U) n x) =
      exteriorPower.ιMulti (X.presheaf.obj V) n (fun k => M.map j (x k)) :=
  exteriorPowerSemilinearMap_wedge (R := X.presheaf.obj U) (S := X.presheaf.obj V) n (M.restrictₛₗ j) x

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option backward.isDefEq.respectTransparency false in
private def schemeExteriorPowerPresheafMap
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ)
    {U V : X.Opensᵒᵖ} (j : U ⟶ V) :
    ModuleCat.of (X.presheaf.obj U) (schemeSectionExteriorPower M n U) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map j).hom).obj
        (ModuleCat.of (X.presheaf.obj V) (schemeSectionExteriorPower M n V)) := by
  let f := schemeExteriorPowerPresheafSemilinearMap M n j
  exact ModuleCat.ofHom
    (X := ModuleCat.of (X.presheaf.obj U) (schemeSectionExteriorPower M n U))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map j).hom).obj
      (ModuleCat.of (X.presheaf.obj V) (schemeSectionExteriorPower M n V)))
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r v => by
        change f (r • v) = (X.presheaf.map j).hom r • f v
        exact f.map_smulₛₗ r v }

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior powers of sections, with the semilinear restriction induced
by each map of section rings. -/
def schemeExteriorPowerPresheaf (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ) :
    PresheafOfModulesOfCommRing.{u} X.presheaf :=
  PresheafOfModulesOfCommRing.mk
    (fun U => ModuleCat.of (X.presheaf.obj U) (schemeSectionExteriorPower M n U))
    (schemeExteriorPowerPresheafMap M n)
    (by
      intro U
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext1 x
      change schemeExteriorPowerPresheafSemilinearMap M n (𝟙 U)
        (exteriorPower.ιMulti (X.presheaf.obj U) n x) = exteriorPower.ιMulti (X.presheaf.obj U) n x
      refine (schemeExteriorPowerPresheafSemilinearMap_wedge M n (𝟙 U) x).trans ?_
      have hx : (fun k => M.map (𝟙 U) (x k)) = x :=
        funext (fun k => ConcreteCategory.congr_hom (M.map_id U) (x k))
      exact congrArg (fun v : Fin n → M.obj U => exteriorPower.ιMulti (X.presheaf.obj U) n v) hx)
    (by
      intro U V W f g
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext1 x
      change schemeExteriorPowerPresheafSemilinearMap M n (f ≫ g)
          (exteriorPower.ιMulti (X.presheaf.obj U) n x) =
        schemeExteriorPowerPresheafSemilinearMap M n g
          (schemeExteriorPowerPresheafSemilinearMap M n f (exteriorPower.ιMulti (X.presheaf.obj U) n x))
      let y : Fin n → M.obj V := fun k => M.map f (x k)
      calc
        _ = exteriorPower.ιMulti (X.presheaf.obj W) n (fun k => M.map (f ≫ g) (x k)) :=
          schemeExteriorPowerPresheafSemilinearMap_wedge M n (f ≫ g) x
        _ = exteriorPower.ιMulti (X.presheaf.obj W) n (fun k => M.map g (y k)) :=
          congrArg (exteriorPower.ιMulti (X.presheaf.obj W) n) (funext fun k => M.map_comp_apply f g (x k))
        _ = schemeExteriorPowerPresheafSemilinearMap M n g (exteriorPower.ιMulti (X.presheaf.obj V) n y) :=
          (schemeExteriorPowerPresheafSemilinearMap_wedge M n g y).symm
        _ = _ := congrArg (schemeExteriorPowerPresheafSemilinearMap M n g)
          (schemeExteriorPowerPresheafSemilinearMap_wedge M n f x).symm)

theorem schemeExteriorPowerPresheaf_map_wedge
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ)
    {U V : X.Opensᵒᵖ} (j : U ⟶ V) (x : Fin n → M.obj U) :
    ((schemeExteriorPowerPresheaf M n).map j).hom
        (exteriorPower.ιMulti (X.presheaf.obj U) n x) =
      exteriorPower.ιMulti (X.presheaf.obj V) n (fun k => M.map j (x k)) :=
  schemeExteriorPowerPresheafSemilinearMap_wedge M n j x

variable (K : Type u) [CommRing K] (f : X ⟶ Spec (CommRingCat.of K))

/-- The tensor cube of top relative differentials, prior to sheafification. -/
def schemeCanonicalCubePresheaf (n : ℕ) : PresheafOfModulesOfCommRing.{u} X.presheaf :=
  let M := schemeExteriorPowerPresheaf (schemeRelativeCotangentPresheaf K f) n
  PresheafOfModulesOfCommRing.Monoidal.tensorObj M
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj M M)

/-- Sheafification of the cube of top relative differentials. -/
def schemeCanonicalCube (n : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    (schemeCanonicalCubePresheaf K f n)

end

end Uniruledness.AbelianCover
