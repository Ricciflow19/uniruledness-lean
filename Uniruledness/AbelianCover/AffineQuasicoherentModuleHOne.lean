import Uniruledness.AbelianCover.AffineModuleHOne
import Uniruledness.AbelianCover.QuasicoherentStructureModuleExtensions

/-!
# First derived sections of arbitrary affine quasi-coherent modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

universe u

local instance affineQuasicoherentModuleHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

set_option maxHeartbeats 3100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every quasi-coherent module on an affine spectrum has vanishing
first derived global sections in the category of scheme modules. -/
theorem affineQuasicoherent_moduleHOne_subsingleton (A : CommRingCat.{u}) (M : (Spec A).Modules)
    [M.IsQuasicoherent] : Subsingleton (moduleHOne M) := by
  apply affineModuleHOne_of_extensions_quasicoherent A M
  intro N f g z h
  exact structureModule_extension_quasicoherent f g z h

end Uniruledness.AbelianCover
