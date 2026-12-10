import Uniruledness.AbelianCover.CotangentCechEquivOfSectionwiseBijective
import Uniruledness.AbelianCover.CotangentCechHOneMap
import Uniruledness.AbelianCover.CotangentCechRefinementNaturality

/-!
# Comparison on affine intersections commutes with Čech refinement
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable {P Q : X.Opensᵒᵖ ⥤ ModuleCat.{u} K} (η : P ⟶ Q)
variable (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))

set_option backward.isDefEq.respectTransparency false in
theorem modulePresheafCechHOneEquivOfSectionwiseBijective_apply_mk
    (hU : ∀ T : Finset I, T.Nonempty → Function.Bijective (η.app (op (T.inf U))))
    (x : (modulePresheafCechDifferentialOne P U).ker) :
    modulePresheafCechHOneEquivOfSectionwiseBijective η U hU (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (modulePresheafCechCyclesOneMap (modulePresheafCechMap η U) x) :=
  rfl

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the sectionwise comparison before or after restriction
to a finer cover gives the same class. -/
theorem modulePresheafCechHOneEquivOfSectionwiseBijective_refinement
    (hU : ∀ T : Finset I, T.Nonempty → Function.Bijective (η.app (op (T.inf U))))
    (hV : ∀ T : Finset J, T.Nonempty → Function.Bijective (η.app (op (T.inf V))))
    (c : ModulePresheafCechHOne P U) :
    modulePresheafCechHOneEquivOfSectionwiseBijective η V hV
      (modulePresheafCechRefinementHOne P U V ρ hρ c) =
      modulePresheafCechRefinementHOne Q U V ρ hρ
        (modulePresheafCechHOneEquivOfSectionwiseBijective η U hU c) := by
  let p := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  obtain ⟨x, rfl⟩ := p.range.mkQ_surjective c
  change modulePresheafCechHOneEquivOfSectionwiseBijective η V hV
      (modulePresheafCechRefinementHOne P U V ρ hρ (Submodule.Quotient.mk x)) =
    modulePresheafCechRefinementHOne Q U V ρ hρ
      (modulePresheafCechHOneEquivOfSectionwiseBijective η U hU (Submodule.Quotient.mk x))
  simp only [modulePresheafCechRefinementHOne_apply_mk,
    modulePresheafCechHOneEquivOfSectionwiseBijective_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact (modulePresheafCechRefinement_natural_one U V ρ hρ η x.val).symm

end

end Uniruledness.AbelianCover
