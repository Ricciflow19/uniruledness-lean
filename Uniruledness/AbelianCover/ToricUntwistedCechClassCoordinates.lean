import Uniruledness.AbelianCover.ToricConstantBoundaryCechCycles
import Uniruledness.AbelianCover.ToricRegularCotangentCechHOne
import Uniruledness.AbelianCover.ToricResidueClassCoordinates

/-!
# The class coordinates of the untwisted toric cotangent Čech group
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

/-- The untwisted first cotangent Čech group in the toric
`P, Q, H` coordinates of the residue quotient. -/
def toricUntwistedCotangentCechClassEquiv :
    ToricRegularCotangentCechHOne K (liftCoordinates ⟨0, 0, -(0 : ℤ)⟩) ≃ₗ[K] (Fin 3 → K) :=
  (toricRegularCotangentCechHOneEquiv K 0 (le_refl 0)).trans
    ((toricCotangentFrameCechHOneEquiv K 0 (le_refl 0)).trans
      ((toricConstantBoundaryResidueQuotientEquiv K).symm.trans (toricResidueClassQuotientEquiv K)))

end

end Uniruledness.AbelianCover
