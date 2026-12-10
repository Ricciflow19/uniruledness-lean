import Uniruledness.AppendixA.FrameFactorizations
import Uniruledness.AppendixA.RestrictionUnits

/-!
# Reading a frame transition from its defining functions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism to the structure module reads the transition of two frames
as the ratio of their defining scalars when the left scalar is regular. -/
theorem structureModuleFrameTransition_of_scalar {X : Scheme.{u}} {M : X.Modules}
    (g : M ⟶ structureModule X) (e₀ e₁ : M ≅ structureModule X) (u : Γ(X, ⊤)ˣ)
    (hRegular : Function.Injective fun a : Γ(X, ⊤) =>
      a * structureModuleHomScalar X (e₀.inv ≫ g))
    (h : structureModuleHomScalar X (e₁.inv ≫ g) =
      (u : Γ(X, ⊤)) * structureModuleHomScalar X (e₀.inv ≫ g)) :
    structureModuleIsoUnit X (e₁.symm ≪≫ e₀) = u := by
  apply Units.ext
  change structureModuleHomScalar X (e₁.inv ≫ e₀.hom) = (u : Γ(X, ⊤))
  apply hRegular
  change structureModuleHomScalar X (e₁.inv ≫ e₀.hom) *
    structureModuleHomScalar X (e₀.inv ≫ g) = (u : Γ(X, ⊤)) *
      structureModuleHomScalar X (e₀.inv ≫ g)
  rw [← structureModuleHomScalar_comp]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- The scalar of a structure-module endomorphism restricts along an
open immersion by pulling back its global section. -/
theorem structureModuleHomScalar_restrict_open {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (p : structureModule Y ⟶ structureModule Y) :
    structureModuleHomScalar X ((Scheme.Modules.restrictUnitIso f).inv ≫
      (Scheme.Modules.restrictFunctor f).map p ≫ (Scheme.Modules.restrictUnitIso f).hom) =
      f.appTop (structureModuleHomScalar Y p) := by
  change (f.appIso ⊤).hom (structureModuleApp Y p (f ''ᵁ (⊤ : X.Opens))
    ((f.appIso ⊤).inv (1 : Γ(X, ⊤)))) = _
  rw [map_one, structureModuleHom_one]
  exact congrArg (fun a : Γ(Y, ⊤) ⟶ Γ(X, ⊤) => a (structureModuleHomScalar Y p))
    (restrictTop_appIso_eq_appTop f)

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The defining scalar of a chart frame on a smaller open is the
restriction of its defining scalar on the chart. -/
theorem restrictionFactorization_frame_scalar {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : X ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k]
    (h : f ≫ g = k) {M : Z.Modules} (p : M ⟶ structureModule Z)
    (e : M.restrict g ≅ structureModule Y) :
    let E := restrictionFactorization f g k h M ≪≫ restrictFrame f e
    structureModuleHomScalar X (E.inv ≫ (Scheme.Modules.restrictFunctor k).map p ≫
      (Scheme.Modules.restrictUnitIso k).hom) =
      f.appTop (structureModuleHomScalar Y (e.inv ≫ (Scheme.Modules.restrictFunctor g).map p ≫
        (Scheme.Modules.restrictUnitIso g).hom)) := by
  let F := Scheme.Modules.restrictFunctor f
  let G := Scheme.Modules.restrictFunctor g
  let H := Scheme.Modules.restrictFunctor k
  let u := Scheme.Modules.restrictUnitIso f
  let v := Scheme.Modules.restrictUnitIso g
  let w := Scheme.Modules.restrictUnitIso k
  let E := restrictionFactorization f g k h M
  let U := restrictionFactorization f g k h (structureModule Z)
  let η := (Scheme.Modules.restrictFunctorCongr h.symm) ≪≫ (Scheme.Modules.restrictFunctorComp f g)
  have hNat : H.map p ≫ U.hom = E.hom ≫ F.map (G.map p) := η.hom.naturality p
  have hFactor : U ≪≫ restrictFrame f v = w := by
    let e₀ := Iso.refl (structureModule Z)
    have hg : restrictFrame g e₀ = v := by simp [restrictFrame, e₀, v]
    have hk : restrictFrame k e₀ = w := by simp [restrictFrame, e₀, w]
    rw [← hg, restrictFrame_onFactorization, hk]
  have hUnit : U.hom ≫ F.map v.hom ≫ u.hom = w.hom := by
    exact congrArg Iso.hom hFactor
  have hComp : E.inv ≫ H.map p ≫ w.hom = F.map (G.map p) ≫ F.map v.hom ≫ u.hom := by
    rw [← hUnit, ← Category.assoc (H.map p), hNat]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change structureModuleHomScalar X ((E ≪≫ restrictFrame f e).inv ≫ H.map p ≫ w.hom) = _
  rw [← structureModuleHomScalar_restrict_open f (e.inv ≫ G.map p ≫ v.hom)]
  apply congrArg (structureModuleHomScalar X)
  simp only [Iso.trans_inv, restrictFrame, Functor.mapIso_inv, Category.assoc, Functor.map_comp]
  rw [hComp]

end Uniruledness.AbelianCover
