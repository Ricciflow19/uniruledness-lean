import Mathlib.AlgebraicGeometry.Modules.Tilde
import Uniruledness.AbelianCover.SchemeCotangentAffineOpenGround

/-!
# Coordinate-linear sections on the spectrum of an affine open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

/-- Applying the global section functor of an affine spectrum evaluates
a module map on the top open. -/
theorem moduleSpecΓFunctor_mapIso_apply {A : CommRingCat.{u}} {M N : (Spec A).Modules}
    (e : M ≅ N) (x : (moduleSpecΓFunctor (R := A)).obj M) :
    ((moduleSpecΓFunctor (R := A)).mapIso e).toLinearEquiv x = e.hom.app ⊤ x :=
  rfl

set_option maxHeartbeats 6600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting to the spectrum of an affine open identifies global
sections with the original sections, over the coordinate ring. -/
def affineOpenModuleSectionEquiv {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules) :
    ((moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)) ≃ₗ[Γ(X, U)] Γ(M, U) := by
  let A := Γ(X, U)
  let j := hU.fromSpec
  let W := j ''ᵁ (⊤ : (Spec A).Opens)
  let hW : W = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  let p : op W ⟶ op U := (eqToHom hW.symm).op
  let q : op U ⟶ op W := (eqToHom hW).op
  let e : Γ(M.restrict j, ⊤) ≅ Γ(M, U) :=
    M.restrictAppIso j ⊤ ≪≫ M.presheaf.mapIso (eqToIso (congrArg op hW))
  refine
    { toFun := fun x => e.hom x
      invFun := fun x => e.inv x
      left_inv := fun x => e.hom_inv_id_apply x
      right_inv := fun x => e.inv_hom_id_apply x
      map_add' := fun x y => e.hom.hom.map_add x y
      map_smul' := ?_ }
  intro a x
  let B := Γ(X, W)
  let N := Γ(M, W)
  let P := Γ(M, U)
  let T : (Spec A).Opens := ⊤
  let S := Γ(M.restrict j, T)
  let x' : S := x
  let F := (M.restrictAppIso j T).hom
  letI : Module B N := (M.val.obj (op W)).isModule
  letI : Module A P := (M.val.obj (op U)).isModule
  let y : N := F x'
  have hEq : X.presheaf.map q ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso A).inv :=
    schemeCotangentAffineOpen_appIso_top hU
  have ha := ConcreteCategory.congr_hom hEq a
  change (j.appIso ⊤).hom (X.presheaf.map q a) = (Scheme.ΓSpecIso A).inv a at ha
  have ha' : (j.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv a) = X.presheaf.map q a := by
    rw [← ha, (j.appIso ⊤).hom_inv_id_apply]
  have he (z : S) : (e.hom z : P) = M.presheaf.map p (F z) := by
    change ((M.restrictAppIso j T).hom ≫ M.presheaf.map (eqToIso (congrArg op hW)).hom) z = _
    rw [show (eqToIso (congrArg op hW)).hom = p from Subsingleton.elim _ _,
      ConcreteCategory.comp_apply]
  simp only [RingHom.id_apply, he]
  change (M.presheaf.map p (F (a • x')) : P) = a • (M.presheaf.map p y : P)
  have hTop : T.leTop.op = 𝟙 (op T) := Subsingleton.elim _ _
  have hScalar : (F (a • x') : N) = (j.appIso T).inv ((Scheme.ΓSpecIso A).inv a) • y := by
    rw [Scheme.Modules.smul_Spec_def, hTop, (Spec A).presheaf.map_id, ConcreteCategory.id_apply]
    exact M.smul_restrictAppIso_hom_apply j T _ x'
  rw [hScalar, ha']
  have h := M.val.map_smul p (X.presheaf.map q a) y
  change (M.presheaf.map p (X.presheaf.map q a • y) : P) =
    X.presheaf.map p (X.presheaf.map q a) • (M.presheaf.map p y : P) at h
  rw [h, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp,
    show q ≫ p = 𝟙 (op U) from Subsingleton.elim _ _, X.presheaf.map_id, ConcreteCategory.id_apply]

set_option backward.isDefEq.respectTransparency false in
theorem affineOpenModuleSectionEquiv_apply {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules)
    (x : (moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)) :
    let j := hU.fromSpec
    let W := j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)
    let hW : W = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
    let p : op W ⟶ op U := (eqToHom hW.symm).op
    affineOpenModuleSectionEquiv hU M x = M.presheaf.map p ((M.restrictAppIso j ⊤).hom x) := by
  let j := hU.fromSpec
  let W := j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)
  let hW : W = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  let p : op W ⟶ op U := (eqToHom hW.symm).op
  change ((M.restrictAppIso j ⊤).hom ≫ M.presheaf.map (eqToIso (congrArg op hW)).hom) x =
    M.presheaf.map p ((M.restrictAppIso j ⊤).hom x)
  rw [show (eqToIso (congrArg op hW)).hom = p from Subsingleton.elim _ _, ConcreteCategory.comp_apply]

end

end Uniruledness.AbelianCover
