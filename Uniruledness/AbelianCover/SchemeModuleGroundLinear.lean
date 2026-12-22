import Uniruledness.AbelianCover.SchemeModuleGroundPresheaf
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The category of scheme modules is linear over the coefficient ring
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication of a sheaf morphism by a coefficient of the
ground ring, defined by its action on sections. -/
def schemeModuleGroundScalarHom {M N : X.Modules} (r : K) (p : M ⟶ N) : M ⟶ N :=
  ⟨{ app := fun U => by
       let B := Γ(X, U.unop)
       let P := M.val.obj U
       let Q := N.val.obj U
       letI : Module B P := P.isModule
       letI : Module B Q := Q.isModule
       let b : B := schemeSectionsGroundHom K f U.unop r
       let pU : P →ₗ[B] Q := (p.val.app U).hom
       exact ModuleCat.ofHom (b • pU)
     naturality := by
       intro U V i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       let B := Γ(X, U.unop)
       let C := Γ(X, V.unop)
       let P := N.val.obj U
       let Q := N.val.obj V
       letI : Module B P := P.isModule
       letI : Module C Q := Q.isModule
       let a : B := schemeSectionsGroundHom K f U.unop r
       let b : C := schemeSectionsGroundHom K f V.unop r
       let y : P := p.val.app U x
       let z : Q := N.val.map i y
       have h := PresheafOfModules.naturality_apply p.val i x
       have hr := ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality K f i) r
       have hs := N.val.map_smul i a y
       change (N.presheaf.map i (a • y) : Q) = (X.presheaf.map i a : C) • z at hs
       change b • (p.val.app V (M.val.map i x) : Q) = (N.presheaf.map i (a • y) : Q)
       rw [hs, h]
       exact congrArg (fun t : C => t • z) hr.symm }⟩

@[simp]
theorem schemeModuleGroundScalarHom_app {M N : X.Modules} (r : K) (p : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) :
    (schemeModuleGroundScalarHom K f r p).app U x = schemeSectionsGroundHom K f U r • p.app U x :=
  rfl

private theorem schemeModuleGroundHom_ext {M N : X.Modules} {p q : M ⟶ N}
    (h : ∀ (U : X.Opens) (x : Γ(M, U)), p.app U x = q.app U x) : p = q :=
  Scheme.Modules.hom_ext p q fun U => ConcreteCategory.hom_ext _ _ (h U)

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of coefficients along a structure morphism makes its
category of sheaf modules a linear category over the ground ring. -/
def schemeModuleGroundLinear : Linear K X.Modules where
  homModule M N :=
    { smul := schemeModuleGroundScalarHom K f
      one_smul := fun p => schemeModuleGroundHom_ext fun U x => by
        change (schemeModuleGroundScalarHom K f 1 p).app U x = p.app U x
        simp only [schemeModuleGroundScalarHom_app, map_one, one_smul]
      mul_smul := fun a b p => schemeModuleGroundHom_ext fun U x => by
        change (schemeModuleGroundScalarHom K f (a * b) p).app U x =
          (schemeModuleGroundScalarHom K f a (schemeModuleGroundScalarHom K f b p)).app U x
        simp only [schemeModuleGroundScalarHom_app, map_mul, mul_smul]
      smul_zero := fun a => schemeModuleGroundHom_ext fun U x => by
        change schemeSectionsGroundHom K f U a • (0 : Γ(N, U)) = 0
        exact smul_zero _
      zero_smul := fun p => schemeModuleGroundHom_ext fun U x => by
        change schemeSectionsGroundHom K f U 0 • p.app U x = 0
        rw [map_zero, zero_smul]
      smul_add := fun a p q => schemeModuleGroundHom_ext fun U x => by
        change (schemeModuleGroundScalarHom K f a (p + q)).app U x =
          (schemeModuleGroundScalarHom K f a p + schemeModuleGroundScalarHom K f a q).app U x
        simp only [schemeModuleGroundScalarHom_app, Scheme.Modules.Hom.add_app,
          AddCommGrpCat.hom_add_apply, smul_add]
      add_smul := fun a b p => schemeModuleGroundHom_ext fun U x => by
        change (schemeModuleGroundScalarHom K f (a + b) p).app U x =
          (schemeModuleGroundScalarHom K f a p + schemeModuleGroundScalarHom K f b p).app U x
        simp only [schemeModuleGroundScalarHom_app, Scheme.Modules.Hom.add_app,
          AddCommGrpCat.hom_add_apply, map_add, add_smul] }
  smul_comp _ _ _ a p q := schemeModuleGroundHom_ext fun U x => by
    change (schemeModuleGroundScalarHom K f a p ≫ q).app U x =
      (schemeModuleGroundScalarHom K f a (p ≫ q)).app U x
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      schemeModuleGroundScalarHom_app, Scheme.Modules.Hom.app_smul]
  comp_smul _ _ _ p a q := schemeModuleGroundHom_ext fun U x => by
    change (p ≫ schemeModuleGroundScalarHom K f a q).app U x =
      (schemeModuleGroundScalarHom K f a (p ≫ q)).app U x
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, schemeModuleGroundScalarHom_app]

end

end Uniruledness.AbelianCover
