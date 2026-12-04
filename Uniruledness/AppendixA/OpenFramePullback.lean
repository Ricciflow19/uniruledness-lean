import Uniruledness.AppendixA.RestrictPullbackComposition
import Uniruledness.AppendixA.FrameFactorizations

/-!
# Pullback frames from open-chart frames

A frame on an open restriction may be transferred to the pullback.
The transfer commutes with restricting the frame to a smaller chart.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- View a frame on an open restriction as a frame on the corresponding pullback. -/
noncomputable def openFramePullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M : Y.Modules} (e : M.restrict f ≅ structureModule X) :
    (Scheme.Modules.pullback f).obj M ≅ structureModule X :=
  (Scheme.Modules.restrictFunctorIsoPullback f).symm.app M ≪≫ e

set_option backward.isDefEq.respectTransparency false in
theorem pullbackFrame_precomp {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : Y.Modules} (i : M ≅ N) (e : N ≅ structureModule Y) :
    pullbackFrame f (i ≪≫ e) = (Scheme.Modules.pullback f).mapIso i ≪≫ pullbackFrame f e := by
  apply Iso.ext
  simp [pullbackFrame, Functor.mapIso, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem openFramePullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] {M : Z.Modules}
    (e : M.restrict g ≅ structureModule Y) :
    openFramePullback (f ≫ g) ((Scheme.Modules.restrictFunctorComp f g).app M ≪≫ restrictFrame f e) =
      (Scheme.Modules.pullbackComp f g).symm.app M ≪≫ pullbackFrame f (openFramePullback g e) := by
  let F := Scheme.Modules.pullback f
  let u := (Scheme.Modules.restrictFunctorComp f g).app M
  let tf := (Scheme.Modules.restrictFunctorIsoPullback f).app (M.restrict g)
  let tg := (Scheme.Modules.restrictFunctorIsoPullback g).app M
  let tfg := (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).app M
  let p := (Scheme.Modules.pullbackComp f g).app M
  have h := congrArg (fun n => n.app M) (restrictFunctorIsoPullback_comp f g)
  change u.hom ≫ tf.hom ≫ F.map tg.hom = tfg.hom ≫ p.inv at h
  have hc : tfg.inv ≫ u.hom ≫ tf.hom = p.inv ≫ (F.mapIso tg).inv := by
    apply (cancel_epi tfg.hom).mp
    apply (cancel_mono (F.mapIso tg).hom).mp
    have ht : (F.mapIso tg).inv ≫ (F.mapIso tg).hom = 𝟙 _ := (F.mapIso tg).inv_hom_id
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ht, Category.comp_id]
    exact h
  rw [restrictFrame_eq_pullbackFrame f]
  unfold openFramePullback
  rw [pullbackFrame_precomp]
  apply Iso.ext
  change tfg.inv ≫ u.hom ≫ tf.hom ≫ (pullbackFrame f e).hom =
    p.inv ≫ (F.mapIso tg).inv ≫ (pullbackFrame f e).hom
  simpa only [Category.assoc] using congrArg (· ≫ (pullbackFrame f e).hom) hc

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionFactorization_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] (M : Z.Modules) :
    restrictionFactorization f g (f ≫ g) rfl M = (Scheme.Modules.restrictFunctorComp f g).app M := by
  apply Iso.ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (restrictionFactorization f g (f ≫ g) rfl M).hom.app (unop V) x =
    ((Scheme.Modules.restrictFunctorComp f g).hom.app M).app (unop V) x
  rw [restrictionFactorization_hom_app, Scheme.Modules.restrictFunctorComp_hom_app_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transferring an induced frame to pullback agrees with pulling back the original frame. -/
theorem openFramePullback_onFactorization {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k]
    (h : f ≫ g = k) {M : Z.Modules} (e : M.restrict g ≅ structureModule Y) :
    openFramePullback k (restrictionFactorization f g k h M ≪≫ restrictFrame f e) =
      (Scheme.Modules.pullbackCongr h.symm).app M ≪≫ (Scheme.Modules.pullbackComp f g).symm.app M ≪≫
        pullbackFrame f (openFramePullback g e) := by
  subst k
  rw [restrictionFactorization_comp_eq]
  change _ = Iso.refl _ ≪≫ (Scheme.Modules.pullbackComp f g).symm.app M ≪≫
    pullbackFrame f (openFramePullback g e)
  rw [Iso.refl_trans]
  exact openFramePullback_comp f g e

end Uniruledness.AppendixA
