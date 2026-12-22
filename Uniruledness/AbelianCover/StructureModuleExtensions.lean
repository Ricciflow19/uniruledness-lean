import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Uniruledness.AbelianCover.ModuleOpenRestrictionExact
import Uniruledness.AbelianCover.StructureModuleLocalSplittings
import Uniruledness.AppendixA.ToricDescendedLineBundles

/-!
# Extensions of the structure module by itself
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The structure module is free on the unit section. -/
theorem structureModule_isQuasicoherent (X : Scheme.{u}) : (structureModule X).IsQuasicoherent := by
  let F := SheafOfModules.free (R := X.ringCatSheaf) (PUnit.{u + 1})
  let e : F ≅ structureModule X := coproductUniqueIso _
  have hF : F.IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.free (R := X.ringCatSheaf) (PUnit.{u + 1})).IsQuasicoherent
  exact (hF.nonempty_quasicoherentData.some.ofIsIso e.hom).isQuasicoherent

set_option backward.isDefEq.respectTransparency false in
private noncomputable def twoFreePresentation {X : Scheme.{u}} (U : X.Opens) :
    (((structureModule X).over U) ⊞ ((structureModule X).over U)).Presentation := by
  let R := X.ringCatSheaf.over U
  let e₁ : SheafOfModules.free (R := R) (PUnit.{u + 1}) ≅ SheafOfModules.unit R :=
    coproductUniqueIso _
  let e₂ : SheafOfModules.free (R := R) (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ≅
      SheafOfModules.unit R ⊞ SheafOfModules.unit R :=
    (SheafOfModules.freeSumIso (R := R) _ _).symm ≪≫ coprod.mapIso e₁ e₁ ≪≫
      (biprod.isoCoprod _ _).symm
  let z : SheafOfModules.free (R := R) (PEmpty.{u + 1}) ⟶
      SheafOfModules.free (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := 0
  have hz : z ≫ e₂.hom = 0 := by simp [z]
  refine SheafOfModules.presentationOfIsCokernelFree z e₂.hom hz ?_
  refine CokernelCofork.IsColimit.ofπ' e₂.hom hz (fun f _ => ⟨e₂.inv ≫ f, ?_⟩)
  simp

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any extension of the structure module by itself is locally free of rank
two and hence quasi-coherent. -/
theorem structureModule_extension_isQuasicoherent {X : Scheme.{u}} {N : X.Modules}
    (f : structureModule X ⟶ N) (g : N ⟶ structureModule X) (z : f ≫ g = 0)
    (h : (ShortComplex.mk f g z).ShortExact) : N.IsQuasicoherent := by
  classical
  let S := ShortComplex.mk f g z
  letI : Epi g := h.epi_g
  choose U hx s hs using structureModule_epi_locally_splits g
  refine (show N.QuasicoherentData from
    { I := X
      X := U
      coversTop := ?_
      presentation := ?_ }).isQuasicoherent
  · rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x _
    exact le_iSup U x (hx x)
  · intro x
    let W := U x
    let F := Scheme.Modules.overEquiv W
    let C := Scheme.Modules.overFunctorEquiv W
    let T := S.map (Scheme.Modules.restrictFunctor W.ι)
    let e := Scheme.Modules.restrictUnitIso W.ι
    have hT : T.ShortExact := moduleOpenRestriction_shortExact W.ι h
    have hSection : (e.hom ≫ s x) ≫ T.g = 𝟙 T.X₃ := by
      apply (cancel_mono e.hom).mp
      change ((e.hom ≫ s x) ≫ T.g) ≫ e.hom = 𝟙 T.X₃ ≫ e.hom
      simp only [Category.assoc, Category.id_comp]
      rw [show s x ≫ T.g ≫ e.hom = 𝟙 _ from hs x, Category.comp_id]
    let splitting := ShortComplex.Splitting.ofExactOfSection T hT.exact
      (e.hom ≫ s x) hSection hT.mono_f
    let A := (structureModule X).over W
    let a : F.functor.obj A ≅ T.X₁ := C.app (structureModule X)
    let b : F.functor.obj A ≅ T.X₃ := C.app (structureModule X)
    let E : F.functor.obj (N.over W) ≅ F.functor.obj (A ⊞ A) :=
      C.app N ≪≫ splitting.isoBinaryBiproduct ≪≫ biprod.mapIso a.symm b.symm ≪≫
        biprod.isoCoprod _ _ ≪≫ PreservesColimitPair.iso F.functor A A ≪≫
        F.functor.mapIso (biprod.isoCoprod A A).symm
    exact SheafOfModules.Presentation.ofIsIso
      (F.fullyFaithfulFunctor.preimageIso E).inv (twoFreePresentation W)

end Uniruledness.AbelianCover
