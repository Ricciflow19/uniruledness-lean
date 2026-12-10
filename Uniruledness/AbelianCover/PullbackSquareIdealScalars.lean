import Uniruledness.AbelianCover.PullbackStructureModuleScalars

/-!
# Framed ideal scalars on a pullback square
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Across a commutative square with open horizontal charts, the
restricted scalar of a pulled-back structure map is associated to the
pullback of its original chart scalar. -/
theorem pullbackSquare_structureMap_scalar_associated {X U Y Z : Scheme.{u}}
    (v : U ⟶ Z) (p : Z ⟶ X) (f : Y ⟶ X) (b : U ⟶ Y)
    [IsOpenImmersion v] [IsOpenImmersion f] (h : v ≫ p = b ≫ f)
    {M : X.Modules} (q : M ⟶ structureModule X) (e : M.restrict f ≅ structureModule Y) :
    let Q := (Scheme.Modules.pullback p).obj M
    let μ := (Scheme.Modules.pullback p).map q ≫ (pullbackStructureModuleIso p).hom
    ∃ E : Q.restrict v ≅ structureModule U,
      Associated
        (b.appTop (structureModuleHomScalar Y (e.inv ≫ (Scheme.Modules.restrictFunctor f).map q ≫
          (Scheme.Modules.restrictUnitIso f).hom)))
        (structureModuleHomScalar U (E.inv ≫ (Scheme.Modules.restrictFunctor v).map μ ≫
          (Scheme.Modules.restrictUnitIso v).hom)) := by
  let Q := (Scheme.Modules.pullback p).obj M
  let μ := (Scheme.Modules.pullback p).map q ≫ (pullbackStructureModuleIso p).hom
  let e' := ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm ≪≫ e
  let eV := pullbackFactorization v p (v ≫ p) rfl M
  let eB := pullbackFactorization b f (v ≫ p) h.symm M
  let T := eV.symm ≪≫ eB
  let H := pullbackFrame b e'
  let F := T ≪≫ H
  let C := (Scheme.Modules.restrictFunctorIsoPullback v).app Q
  let E := C ≪≫ F
  let μV := (Scheme.Modules.pullback v).map μ ≫ (pullbackStructureModuleIso v).hom
  let μB := (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback f).map q ≫
    (pullbackStructureModuleIso f).hom) ≫ (pullbackStructureModuleIso b).hom
  have hV : eV.hom ≫ μV =
      (Scheme.Modules.pullback (v ≫ p)).map q ≫ (pullbackStructureModuleIso (v ≫ p)).hom :=
    pullbackFactorization_structureMap v p (v ≫ p) rfl q
  have hB : eB.hom ≫ μB =
      (Scheme.Modules.pullback (v ≫ p)).map q ≫ (pullbackStructureModuleIso (v ≫ p)).hom :=
    pullbackFactorization_structureMap b f (v ≫ p) h.symm q
  have hT : T.hom ≫ μB = μV := by
    change (eV.inv ≫ eB.hom) ≫ μB = μV
    rw [Category.assoc, hB, ← hV, Iso.inv_hom_id_assoc]
  have hC : C.symm ≪≫ E = F := by
    simp only [E, Iso.symm_self_id_assoc]
  have hP := openFramePullback_structureMap_scalar_associated v E μ
  change Associated (structureModuleHomScalar U (E.inv ≫ (Scheme.Modules.restrictFunctor v).map μ ≫
    (Scheme.Modules.restrictUnitIso v).hom))
    (structureModuleHomScalar U ((C.symm ≪≫ E).inv ≫ μV)) at hP
  rw [hC] at hP
  have hScalar : structureModuleHomScalar U (F.inv ≫ μV) =
      b.appTop (structureModuleHomScalar Y (e'.inv ≫ (Scheme.Modules.pullback f).map q ≫
        (pullbackStructureModuleIso f).hom)) := by
    rw [← hT]
    change structureModuleHomScalar U ((H.inv ≫ T.inv) ≫ T.hom ≫ μB) = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact pullbackFrame_structureMap_scalar b e' ((Scheme.Modules.pullback f).map q ≫
      (pullbackStructureModuleIso f).hom)
  rw [hScalar] at hP
  obtain ⟨u, hu⟩ := openFramePullback_structureMap_scalar_associated f e q
  refine ⟨E, ?_⟩
  apply Associated.trans _ hP.symm
  refine ⟨Units.map b.appTop.hom.toMonoidHom u, ?_⟩
  exact (map_mul b.appTop _ _).symm.trans (congrArg (fun a : Γ(Y, ⊤) => b.appTop a) hu)

end

end Uniruledness.AbelianCover
