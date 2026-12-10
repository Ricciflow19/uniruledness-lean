import Uniruledness.AppendixA.PullbackFactorizations

/-!
# Structure-module scalars under pullback and factorization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- On structure modules, pulling back an endomorphism pulls back its
defining scalar. -/
theorem structureModuleHomScalar_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : structureModule Y ⟶ structureModule Y) :
    structureModuleHomScalar X ((pullbackStructureModuleIso f).inv ≫
      (Scheme.Modules.pullback f).map p ≫ (pullbackStructureModuleIso f).hom) =
      f.appTop (structureModuleHomScalar Y p) := by
  let a := structureModuleHomScalar Y p
  have h : p = structureModuleMultiply Y a := by
    apply structureModuleHomScalar_injective Y
    exact (structureModuleHomScalar_multiply Y a).symm
  change structureModuleHomScalar X ((pullbackStructureModuleIso f).inv ≫
    (Scheme.Modules.pullback f).map p ≫ (pullbackStructureModuleIso f).hom) = f.appTop a
  rw [h, pullbackStructureModuleMultiply, Iso.inv_hom_id_assoc, structureModuleHomScalar_multiply]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a framed map to the structure module pulls back the
defining scalar in the pulled-back frame. -/
theorem pullbackFrame_structureMap_scalar {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (e : M ≅ structureModule Y) (p : M ⟶ structureModule Y) :
    structureModuleHomScalar X ((pullbackFrame f e).inv ≫ (Scheme.Modules.pullback f).map p ≫
      (pullbackStructureModuleIso f).hom) =
      f.appTop (structureModuleHomScalar Y (e.inv ≫ p)) := by
  rw [← structureModuleHomScalar_pullback f (e.inv ≫ p)]
  simp only [pullbackFrame, Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Functor.map_comp]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Comparing restriction with pullback on an open immersion changes
the defining scalar by the unit comparing the two structure-module frames. -/
theorem openFramePullback_structureMap_scalar_associated {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M : Y.Modules} (e : M.restrict f ≅ structureModule X)
    (p : M ⟶ structureModule Y) :
    let e' := ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm ≪≫ e
    Associated
      (structureModuleHomScalar X (e.inv ≫ (Scheme.Modules.restrictFunctor f).map p ≫
        (Scheme.Modules.restrictUnitIso f).hom))
      (structureModuleHomScalar X (e'.inv ≫ (Scheme.Modules.pullback f).map p ≫
        (pullbackStructureModuleIso f).hom)) := by
  let H := Scheme.Modules.restrictFunctorIsoPullback f
  let R := Scheme.Modules.restrictFunctor f
  let P := Scheme.Modules.pullback f
  let U := Scheme.Modules.restrictUnitIso f
  let V := pullbackStructureModuleIso f
  let e' := (H.app M).symm ≪≫ e
  let T := U.symm ≪≫ H.app (structureModule Y) ≪≫ V
  have hNat : R.map p ≫ (H.app (structureModule Y)).hom = (H.app M).hom ≫ P.map p :=
    H.hom.naturality p
  have hEq : e'.inv ≫ P.map p ≫ V.hom = (e.inv ≫ R.map p ≫ U.hom) ≫ T.hom := by
    simp only [e', T, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Iso.hom_inv_id_assoc]
    simpa only [Category.assoc] using
      congrArg (fun q => e.inv ≫ q ≫ V.hom) hNat.symm
  change Associated (structureModuleHomScalar X (e.inv ≫ R.map p ≫ U.hom))
    (structureModuleHomScalar X (e'.inv ≫ P.map p ≫ V.hom))
  refine ⟨structureModuleIsoUnit X T, ?_⟩
  rw [hEq, structureModuleHomScalar_comp] <;> rfl

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism into the structure module pulls back coherently under
a factorization of the scheme map. -/
theorem pullbackFactorization_structureMap {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    {M : Z.Modules} (p : M ⟶ structureModule Z) :
    (pullbackFactorization f g k h M).hom ≫ (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback g).map p ≫ (pullbackStructureModuleIso g).hom) ≫
        (pullbackStructureModuleIso f).hom =
    (Scheme.Modules.pullback k).map p ≫ (pullbackStructureModuleIso k).hom := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let H := Scheme.Modules.pullback k
  let E := pullbackFactorization f g k h M
  let U := pullbackFactorization f g k h (structureModule Z)
  let η := Scheme.Modules.pullbackCongr h.symm ≪≫ (Scheme.Modules.pullbackComp f g).symm
  have hNat : H.map p ≫ U.hom = E.hom ≫ F.map (G.map p) := η.hom.naturality p
  have hUnit : U.hom ≫ F.map (pullbackStructureModuleIso g).hom ≫ (pullbackStructureModuleIso f).hom =
      (pullbackStructureModuleIso k).hom := by
    simpa only [U, F, pullbackFactorization, pullbackFrame, Iso.trans_hom, Functor.mapIso_hom,
      Functor.mapIso_refl, Iso.refl_hom, Functor.map_id, Category.id_comp, Category.assoc] using
      congrArg Iso.hom (pullbackFrame_onFactorization f g k h (Iso.refl (structureModule Z)))
  change E.hom ≫ F.map (G.map p ≫ (pullbackStructureModuleIso g).hom) ≫
    (pullbackStructureModuleIso f).hom = H.map p ≫ (pullbackStructureModuleIso k).hom
  rw [Functor.map_comp]
  calc
    E.hom ≫ (F.map (G.map p) ≫ F.map (pullbackStructureModuleIso g).hom) ≫
        (pullbackStructureModuleIso f).hom =
      (E.hom ≫ F.map (G.map p)) ≫ F.map (pullbackStructureModuleIso g).hom ≫
        (pullbackStructureModuleIso f).hom := by simp only [Category.assoc]
    _ = H.map p ≫ (pullbackStructureModuleIso k).hom := by
      rw [← hNat, Category.assoc, hUnit]

end

end Uniruledness.AbelianCover
