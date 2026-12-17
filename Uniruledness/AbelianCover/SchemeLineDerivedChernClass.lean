import Uniruledness.AbelianCover.AffineCoverCotangentCechDerivedHOne
import Uniruledness.AbelianCover.CotangentCechLineFrames

/-!
# Classes of framed line modules in derived cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

universe u

noncomputable section

local instance lineDerivedChernHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Transport the logarithmic transition class of a line module to
the first derived cohomology of the actual cotangent sheaf. -/
def schemeLineFrameDerivedChernClass (M : X.Modules) (U : I → X.Opens)
    (hAff : ∀ J : Finset I, J.Nonempty → IsAffineOpen (J.inf U)) (hCover : iSup U = ⊤)
    (E : ∀ i, SchemeLineFrame M (U i)) :
    moduleHOne (schemeRelativeCotangentSheaf K f) := by
  letI := schemeModuleGroundLinear K f
  exact affineCoverCotangentCechDerivedHOneEquiv K f U hAff hCover
    (schemeLineFrameChernClass M K f U E)

end

end Uniruledness.AbelianCover
