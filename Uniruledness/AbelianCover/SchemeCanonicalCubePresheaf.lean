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

private def schemeExteriorPowerPresheafMap
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ)
    {U V : X.Opensᵒᵖ} (j : U ⟶ V) :
    ModuleCat.of (X.presheaf.obj U) (⋀[X.presheaf.obj U]^n M.obj U) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map j).hom).obj
        (ModuleCat.of (X.presheaf.obj V) (⋀[X.presheaf.obj V]^n M.obj V)) := by
  let f := exteriorPowerSemilinearMap n (M.restrictₛₗ j)
  exact ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r v => f.map_smulₛₗ r v }

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior powers of sections, with the semilinear restriction induced
by each map of section rings. -/
def schemeExteriorPowerPresheaf (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ) :
    PresheafOfModulesOfCommRing.{u} X.presheaf :=
  PresheafOfModulesOfCommRing.mk
    (fun U => ModuleCat.of (X.presheaf.obj U) (⋀[X.presheaf.obj U]^n M.obj U))
    (schemeExteriorPowerPresheafMap M n)
    (by
      intro U
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext1 x
      change exteriorPowerSemilinearMap n (M.restrictₛₗ (𝟙 U))
        (exteriorPower.ιMulti (X.presheaf.obj U) n x) = exteriorPower.ιMulti (X.presheaf.obj U) n x
      rw [exteriorPowerSemilinearMap_wedge]
      apply congrArg (exteriorPower.ιMulti (X.presheaf.obj U) n)
      funext k
      change M.map (𝟙 U) (x k) = x k
      rw [PresheafOfModules.map_id] <;> rfl)
    (by
      intro U V W f g
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext1 x
      change exteriorPowerSemilinearMap n (M.restrictₛₗ (f ≫ g))
          (exteriorPower.ιMulti (X.presheaf.obj U) n x) =
        exteriorPowerSemilinearMap n (M.restrictₛₗ g)
          (exteriorPowerSemilinearMap n (M.restrictₛₗ f) (exteriorPower.ιMulti (X.presheaf.obj U) n x))
      simp only [exteriorPowerSemilinearMap_wedge]
      apply congrArg (exteriorPower.ιMulti (X.presheaf.obj W) n)
      funext k
      exact M.map_comp_apply f g (x k))

theorem schemeExteriorPowerPresheaf_map_wedge
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) (n : ℕ)
    {U V : X.Opensᵒᵖ} (j : U ⟶ V) (x : Fin n → M.obj U) :
    ((schemeExteriorPowerPresheaf M n).map j).hom
        (exteriorPower.ιMulti (X.presheaf.obj U) n x) =
      exteriorPower.ιMulti (X.presheaf.obj V) n (fun k => M.map j (x k)) :=
  exteriorPowerSemilinearMap_wedge n (M.restrictₛₗ j) x

variable (K : Type u) [CommRing K] (f : X ⟶ Spec (CommRingCat.of K))

/-- The tensor cube of top relative differentials, prior to sheafification. -/
def schemeCanonicalCubePresheaf (n : ℕ) : PresheafOfModulesOfCommRing.{u} X.presheaf :=
  let M := schemeExteriorPowerPresheaf (schemeRelativeCotangentPresheaf K f) n
  tensorObj M (tensorObj M M)

/-- Sheafification of the cube of top relative differentials. -/
def schemeCanonicalCube (n : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    (schemeCanonicalCubePresheaf K f n)

end

end Uniruledness.AbelianCover
