import Uniruledness.AbelianCover.AffineSectionsDetectIsomorphism
import Uniruledness.AbelianCover.ClosedSubschemeIdealModuleFrames

/-!
# The unit ideal module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the module of the unit ideal into the structure
module is an isomorphism. -/
theorem closedSubschemeUnitIdeal_isIso (X : Scheme.{u}) :
    IsIso (kernel.ι (pushforwardUnitMap (⊤ : X.IdealSheafData).subschemeι)) := by
  let I : X.IdealSheafData := ⊤
  let j := kernel.ι (pushforwardUnitMap I.subschemeι)
  change IsIso j
  apply schemeModule_isIso_of_affine_sections
  intro U _
  let E := closedSubschemeIdealModuleSections I U
  have hVal (x : Γ(closedSubschemeIdealModule I, U.val)) :
      (E x).val = j.app U.val x :=
    closedSubschemeIdealModuleSections_val I U x
  constructor
  · intro x y h
    exact E.injective (Subtype.ext ((hVal x).trans (h.trans (hVal y).symm)))
  · intro a
    let z : I.ideal U := ⟨a, by change a ∈ (⊤ : Ideal Γ(X, U.val)); trivial⟩
    exact ⟨E.symm z, (hVal (E.symm z)).symm.trans (congrArg Subtype.val (E.apply_symm_apply z))⟩

end

end Uniruledness.AbelianCover
