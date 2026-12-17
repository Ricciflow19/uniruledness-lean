import Uniruledness.AbelianCover.ClosedSubschemeIdealOpenRestriction

/-!
# Pullback of the ideal module of a closed subscheme under an isomorphism
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable {X Y A : Scheme.{u}} (e : Y ≅ X) (s : A ⟶ X) [IsClosedImmersion s]

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the defining ideal under an isomorphism
is the defining ideal of the inverse image closed immersion. -/
theorem closedSubschemeKer_comap_iso :
    s.ker.comap e.hom = (s ≫ e.inv).ker := by
  let a : pullback e.hom s ⟶ A := pullback.snd e.hom s
  let b : pullback e.hom s ⟶ Y := pullback.fst e.hom s
  letI : IsIso a := inferInstanceAs (IsIso (pullback.snd e.hom s))
  have hComp : inv a ≫ b = s ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    calc
      (inv a ≫ b) ≫ e.hom = inv a ≫ (a ≫ s) := by
        rw [Category.assoc]
        exact congrArg (fun m => inv a ≫ m) (pullback.condition (f := e.hom) (g := s))
      _ = s := by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = (s ≫ e.inv) ≫ e.hom := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  calc
    s.ker.comap e.hom = b.ker := (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion s e.hom).symm
    _ = (inv a ≫ b).ker := (Scheme.Hom.ker_comp_of_isIso (inv a) b).symm
    _ = _ := congrArg Scheme.Hom.ker hComp

set_option backward.isDefEq.respectTransparency false in
/-- The defining ideal line module pulls back by the same inverse-image
formula, with the usual scheme module pullback functor. -/
def closedSubschemeIdealModulePullbackIso :
    (Scheme.Modules.pullback e.hom).obj (closedSubschemeIdealModule s.ker) ≅
      closedSubschemeIdealModule (s ≫ e.inv).ker := by
  letI : IsOpenImmersion e.hom := inferInstance
  let M := closedSubschemeIdealModule s.ker
  exact ((Scheme.Modules.restrictFunctorIsoPullback e.hom).app M).symm ≪≫
    closedSubschemeIdealModuleRestrictIso e.hom s.ker ≪≫
      eqToIso (congrArg closedSubschemeIdealModule (closedSubschemeKer_comap_iso e s))

end

end Uniruledness.AbelianCover
