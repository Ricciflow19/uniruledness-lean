import Uniruledness.AbelianCover.CotangentCechUnitTransitions
import Uniruledness.AbelianCover.SchemeLineFrames

/-!
# Cotangent Čech classes of framed line modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable {X : Scheme.{u}} (M : X.Modules)
variable (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K))

/-- The first cotangent Čech class of a line module with given local frames. -/
def schemeLineFrameChernClass {Index : Type} [DecidableEq Index]
    (V : Index → X.Opens) (F : ∀ i, SchemeLineFrame M (V i)) :
    ModulePresheafCechHOne (schemeCotangentPresheaf K f) V :=
  cotangentCechUnitClass (schemeSectionsOver K f) V (schemeLineFrameTransitions M V F K f)

/-- Two families of frames on the same cover give the same first
cotangent Čech class. -/
theorem schemeLineFrameChernClass_frameChange {Index : Type} [DecidableEq Index]
    (V : Index → X.Opens) (E' F' : ∀ i, SchemeLineFrame M (V i)) :
    schemeLineFrameChernClass M K f V F' = schemeLineFrameChernClass M K f V E' := by
  obtain ⟨a, ha⟩ := schemeLineFrameTransitions_frameChange M K f V E' F'
  exact cotangentCechUnitClass_frameChange (schemeSectionsOver K f) V _ _ a ha

end

end Uniruledness.AbelianCover
