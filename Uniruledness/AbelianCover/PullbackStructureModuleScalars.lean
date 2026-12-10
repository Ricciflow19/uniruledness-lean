import Uniruledness.AppendixA.PullbackFactorizations

/-!
# Structure-module scalars under pullback and factorization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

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
    simpa only [pullbackFactorization, pullbackFrame, Iso.trans_hom, Functor.mapIso_hom,
      Functor.mapIso_refl, Functor.map_id, Category.id_comp, Category.assoc] using
      congrArg Iso.hom (pullbackFrame_onFactorization f g k h (Iso.refl (structureModule Z)))
  change E.hom ≫ F.map (G.map p ≫ (pullbackStructureModuleIso g).hom) ≫
    (pullbackStructureModuleIso f).hom = H.map p ≫ (pullbackStructureModuleIso k).hom
  rw [Functor.map_comp, ← Category.assoc (E.hom), ← hNat, Category.assoc, hUnit]

end

end Uniruledness.AbelianCover
