import Uniruledness.AbelianCover.ClosedSubschemeIdealOpenRestriction
import Uniruledness.AbelianCover.ClosedSubschemePrincipalIdealFrame

/-!
# The defining function of the principal ideal frame
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X : Scheme.{u}} [IsAffine X] [IsIntegral X]

/-- The frame of a regular principal ideal that sends one to the
chosen local equation. -/
def closedSubschemePrincipalIdealSectionIso (I : X.IdealSheafData) (r : Γ(X, ⊤))
    (hR : I.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r}) (hr : r ≠ 0) :
    structureModule X ≅ closedSubschemeIdealModule I := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let hMem : r ∈ I.ideal U := by rw [hR]; exact Ideal.subset_span (Set.mem_singleton r)
  let f := globalSectionHom (closedSubschemeIdealModule I)
    (closedSubschemeIdealModuleEquation I U r hMem)
  letI : IsIso f := closedSubschemePrincipalIdeal_isIso I r hR hr
  exact asIso f

set_option backward.isDefEq.respectTransparency false in
/-- Composing a principal ideal frame with inclusion into the structure
module multiplies by the chosen equation. -/
theorem closedSubschemePrincipalIdealSectionIso_scalar (I : X.IdealSheafData) (r : Γ(X, ⊤))
    (hR : I.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r}) (hr : r ≠ 0) :
    structureModuleHomScalar X ((closedSubschemePrincipalIdealSectionIso I r hR hr).hom ≫
      kernel.ι (pushforwardUnitMap I.subschemeι)) = r := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let hMem : r ∈ I.ideal U := by rw [hR]; exact Ideal.subset_span (Set.mem_singleton r)
  let M := closedSubschemeIdealModule I
  let x := closedSubschemeIdealModuleEquation I U r hMem
  let f := globalSectionHom M x
  change (kernel.ι (pushforwardUnitMap I.subschemeι)).app ⊤
    (f.app ⊤ (1 : Γ(X, ⊤))) = r
  change (kernel.ι (pushforwardUnitMap I.subschemeι)).app ⊤
    ((globalSectionHom M x).app ⊤ (1 : Γ(X, ⊤))) = r
  rw [globalSectionHom_app_one]
  have hTop : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  rw [hTop, M.presheaf.map_id, ConcreteCategory.id_apply]
  exact closedSubschemeIdealModuleEquation_val I U r hMem

/-- The frame on an affine open where the restricted defining ideal has
a regular principal equation. -/
def closedSubschemePrincipalIdealOpenFrame {Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (r : Γ(X, ⊤))
    (hR : (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r}) (hr : r ≠ 0) :
    (closedSubschemeIdealModule I).restrict f ≅ structureModule X :=
  closedSubschemeIdealModuleRestrictIso f I ≪≫
    (closedSubschemePrincipalIdealSectionIso (I.comap f) r hR hr).symm

set_option backward.isDefEq.respectTransparency false in
theorem closedSubschemePrincipalIdealOpenFrame_scalar {Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (I : Y.IdealSheafData) (r : Γ(X, ⊤))
    (hR : (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r}) (hr : r ≠ 0) :
    structureModuleHomScalar X ((closedSubschemePrincipalIdealOpenFrame f I r hR hr).inv ≫
      (Scheme.Modules.restrictFunctor f).map (kernel.ι (pushforwardUnitMap I.subschemeι)) ≫
        (Scheme.Modules.restrictUnitIso f).hom) = r := by
  simp only [closedSubschemePrincipalIdealOpenFrame, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [← closedSubschemeIdealModuleRestrictIso_hom_ι, Iso.inv_hom_id_assoc]
  exact closedSubschemePrincipalIdealSectionIso_scalar _ _ _ _

end

end Uniruledness.AbelianCover
