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

set_option maxRecDepth 1800 in
set_option backward.isDefEq.respectTransparency false in
/-- The basis vectors are the Chern classes of the three standard
representatives of P, Q, and H. -/
theorem toricCartierChernBasis_apply (i : Fin 3) :
    toricCartierChernBasis K i =
      toricCartierChernClassInTrivialFrame K
        (liftCoordinates (![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩] i)) := by
  let e := toricUntwistedCotangentCechClassEquiv K
  let d : Ray := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩] i
  let coords (p : Ray) : Fin 3 → K := ![-(p.x : K), -(p.y : K), -(p.z : K)]
  have hChern : e (toricCartierChernClassInTrivialFrame K (liftCoordinates d)) = coords d :=
    (toricCartierChernClass_integralCoordinates K (liftCoordinates d)).trans
      (congrArg coords (classCoordinates_lift d))
  have hBasis : -(Pi.basisFun K (Fin 3) i) = coords d := by
    rw [Pi.basisFun_apply]
    funext j
    fin_cases i <;> fin_cases j <;> simp [d, coords, Pi.single_apply]
  apply e.injective
  change e (e.symm (-(Pi.basisFun K (Fin 3) i))) =
    e (toricCartierChernClassInTrivialFrame K (liftCoordinates d))
  exact (e.apply_symm_apply _).trans (hBasis.trans hChern.symm)

end

end Uniruledness.AbelianCover
