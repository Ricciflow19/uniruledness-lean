import Uniruledness.AbelianCover.QuasicoherentBiprodUnit
import Uniruledness.AbelianCover.StructureModuleExtensions

/-!
# Extensions of the unit sheaf by quasi-coherent modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA

universe u

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An extension of the structure module by a quasi-coherent module is
locally their direct sum and is therefore quasi-coherent. -/
theorem structureModule_extension_quasicoherent {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] (f : M ⟶ N) (g : N ⟶ structureModule X) (z : f ≫ g = 0)
    (h : (ShortComplex.mk f g z).ShortExact) : N.IsQuasicoherent := by
  classical
  let S := ShortComplex.mk f g z
  letI : Epi g := h.epi_g
  choose U hx s hs using structureModule_epi_locally_splits g
  have hCover : (Opens.grothendieckTopology X).CoversTop U := by
    rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x _
    exact le_iSup U x (hx x)
  have hLocal (x : X) : (N.over (U x)).IsQuasicoherent := by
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
    let A := M.over W
    let B := (structureModule X).over W
    let a : F.functor.obj A ≅ T.X₁ := C.app M
    let b : F.functor.obj B ≅ T.X₃ := C.app (structureModule X)
    let E : F.functor.obj (N.over W) ≅ F.functor.obj (A ⊞ B) :=
      C.app N ≪≫ splitting.isoBinaryBiproduct ≪≫ biprod.mapIso a.symm b.symm ≪≫
        biprod.isoCoprod _ _ ≪≫ PreservesColimitPair.iso F.functor A B ≪≫
        F.functor.mapIso (biprod.isoCoprod A B).symm
    letI : A.IsQuasicoherent := SheafOfModules.isQuasicoherent_over M W
    let hSum : (A ⊞ B).IsQuasicoherent := quasicoherent_biprod_unit A
    let t := F.fullyFaithfulFunctor.preimageIso E
    exact (hSum.nonempty_quasicoherentData.some.ofIsIso t.inv).isQuasicoherent
  letI : ∀ x, (N.over (U x)).IsQuasicoherent := hLocal
  exact SheafOfModules.IsQuasicoherent.of_coversTop N U hCover

end Uniruledness.AbelianCover
