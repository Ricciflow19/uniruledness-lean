import Uniruledness.AbelianCover.SchemeCotangentDerivationOpenImmersion

/-!
# Relative derivations and the restriction–pushforward adjunction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X) [IsOpenImmersion j]

/-- Postcompose a scheme derivation with a morphism of module sheaves. -/
def schemeCotangentDerivationPostcomp {M N : X.Modules} (p : M ⟶ N)
    (d : SchemeCotangentSheafDerivation K f M) :
    SchemeCotangentSheafDerivation K f N :=
  d.postcomp ((PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).map
    ((SheafOfModules.forget X.ringCatSheaf).map p))

private def derivationFromPushforward (M : Y.Modules)
    (d : SchemeCotangentSheafDerivation K f ((Scheme.Modules.pushforward j).obj M)) :
    SchemeCotangentSheafDerivation K (j ≫ f) M :=
  schemeCotangentDerivationPostcomp K (j ≫ f) ((Scheme.Modules.restrictAdjunction j).counit.app M)
    (schemeCotangentDerivationRestrict K f j _ d)

set_option maxHeartbeats 6600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem derivationFromPushforward_left (M : Y.Modules)
    (d : SchemeCotangentSheafDerivation K (j ≫ f) M) :
    derivationFromPushforward K f j M (schemeCotangentDerivationPushforward K f j M d) = d := by
  ext1
  funext W
  apply AddMonoidHom.ext
  intro x
  let V := W.unop
  let U := j ''ᵁ V
  let i : op (j ⁻¹ᵁ U) ⟶ op V := (eqToHom (j.preimage_image_eq V).symm).op
  let y := j.app U ((j.appIso V).inv x)
  change M.presheaf.map i (d.d y) = d.d x
  have hd := d.d_map i y
  change d.d (Y.presheaf.map i y) = M.presheaf.map i (d.d y) at hd
  rw [← hd]
  have h := ConcreteCategory.congr_hom (j.appIso_hom V) ((j.appIso V).inv x)
  change (j.appIso V).hom ((j.appIso V).inv x) = Y.presheaf.map i y at h
  rw [← h, (j.appIso V).inv_hom_id_apply]

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem derivationFromPushforward_right (M : Y.Modules)
    (d : SchemeCotangentSheafDerivation K f ((Scheme.Modules.pushforward j).obj M)) :
    schemeCotangentDerivationPushforward K f j M (derivationFromPushforward K f j M d) = d := by
  ext1
  funext W
  apply AddMonoidHom.ext
  intro x
  let U := W.unop
  let V := j ⁻¹ᵁ U
  let U' := j ''ᵁ V
  let i : op U ⟶ op U' := (homOfLE (j.image_preimage_le U)).op
  let i' := ((TopologicalSpace.Opens.map j.base).map i.unop).op
  let q : op (j ⁻¹ᵁ U') ⟶ op V := (eqToHom (j.preimage_image_eq V).symm).op
  change M.presheaf.map q (d.d ((j.appIso V).inv (j.app U x))) = d.d x
  have h := ConcreteCategory.congr_hom (j.app_appIso_inv U) x
  change (j.appIso V).inv (j.app U x) = X.presheaf.map i x at h
  have hd := d.d_map i x
  change d.d (X.presheaf.map i x) = M.presheaf.map i' (d.d x) at hd
  rw [h, hd]
  change M.presheaf.map q (M.presheaf.map i' (d.d x)) = d.d x
  have hId : i' ≫ q = 𝟙 (op V) := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, hId,
    M.presheaf.map_id, ConcreteCategory.id_apply]

/-- Relative derivations on the source of an open immersion are
equivalent to relative derivations into the pushforward module. -/
def schemeCotangentDerivationOpenImmersionEquiv (M : Y.Modules) :
    SchemeCotangentSheafDerivation K (j ≫ f) M ≃
      SchemeCotangentSheafDerivation K f ((Scheme.Modules.pushforward j).obj M) where
  toFun := schemeCotangentDerivationPushforward K f j M
  invFun := derivationFromPushforward K f j M
  left_inv := derivationFromPushforward_left K f j M
  right_inv := derivationFromPushforward_right K f j M

end

end Uniruledness.AbelianCover
