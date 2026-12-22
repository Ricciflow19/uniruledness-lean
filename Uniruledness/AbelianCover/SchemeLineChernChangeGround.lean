import Uniruledness.AbelianCover.SchemeLineDerivedChernClass

/-!
# Identifying derived cotangent groups over equal ground morphisms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

universe u

noncomputable section

local instance cotangentGroundIdentificationHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] {X : Scheme.{u}}
variable {f g : X ⟶ Spec (CommRingCat.of K)} (h : f = g)

/-- The linear identification of algebraic cotangent cohomology for
two equal choices of the structure map to the ground field. -/
def derivedCotangentGroundEquiv :
    letI := schemeModuleGroundLinear K f
    letI := schemeModuleGroundLinear K g
    moduleHOne (schemeRelativeCotangentSheaf K f) ≃ₗ[K]
      moduleHOne (schemeRelativeCotangentSheaf K g) := by
  subst g
  letI := schemeModuleGroundLinear K f
  exact LinearEquiv.refl K _

set_option backward.isDefEq.respectTransparency false in
/-- Replacing a ground morphism by an equal one preserves the first
Chern class of the same geometric line frames. -/
theorem derivedCotangentGroundEquiv_chernClass {I : Type} [DecidableEq I] [Fintype I]
    (M : X.Modules) (U : I → X.Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)
    (E : ∀ i, SchemeLineFrame M (U i)) :
    derivedCotangentGroundEquiv K h (schemeLineFrameDerivedChernClass K f M U hA hU E) =
      schemeLineFrameDerivedChernClass K g M U hA hU E := by
  subst g
  rfl

end

end Uniruledness.AbelianCover
