import Uniruledness.AbelianCover.ToricCartierChernClassCoordinates

/-!
# A basis of the untwisted toric cotangent Čech group
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private abbrev trivialFrame : InvariantDivisor := liftCoordinates ⟨0, 0, -(0 : ℤ)⟩

/-- The basis corresponding to the Cartier classes P, Q, and H,
in the orientation of the chosen Čech differential. -/
def toricCartierChernBasis :
    Module.Basis (Fin 3) K (ToricRegularCotangentCechHOne K trivialFrame) :=
  (Pi.basisFun K (Fin 3)).map ((LinearEquiv.neg K).trans
    (toricUntwistedCotangentCechClassEquiv K).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The basis vectors are the Chern classes of the three standard
representatives of P, Q, and H. -/
theorem toricCartierChernBasis_apply (i : Fin 3) :
    toricCartierChernBasis K i =
      toricCartierChernClassInTrivialFrame K
        (liftCoordinates (![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩] i)) := by
  let e := toricUntwistedCotangentCechClassEquiv K
  apply e.injective
  change e (e.symm (-(Pi.basisFun K (Fin 3) i))) =
    toricUntwistedCotangentCechClassEquiv K (toricCartierChernClassInTrivialFrame K _)
  rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply,
    toricCartierChernClass_integralCoordinates, classCoordinates_lift]
  funext j
  fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]

end

end Uniruledness.AbelianCover
