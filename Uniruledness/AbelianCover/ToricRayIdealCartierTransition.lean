import Uniruledness.AppendixA.CartierTransitions

/-!
# Transitions of the local generators of a toric ray ideal
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]

private theorem negativeBoundaryLocalCharacter {i : MaximalChart} {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (a : Fin 6) :
    divisorLocalCharacter (-boundaryDivisor a) i = -(rayExponent hi a : Character) := by
  apply character_eq_of_chartPairings_eq i
  intro b hb
  rw [map_neg, divisorLocalCharacter_pairing _ i hb, ← divisorLocalCharacter_boundary hi a,
    divisorLocalCharacter_pairing _ i hb] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The regular frame of the ray ideal has the transition of the
negative boundary Cartier divisor on every common affine face. -/
theorem toricRayIdealCartierTransition {i j : MaximalChart} {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) (a : Fin 6) :
    (divisorTransition R (-boundaryDivisor a) hi hj : ChartRing R s) *
      rayEquation R hi a = rayEquation R hj a := by
  rw [divisorTransition, characterUnit_val, rayEquation, rayEquation, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  apply Subtype.ext
  change divisorLocalCharacter (-boundaryDivisor a) i - divisorLocalCharacter (-boundaryDivisor a) j +
    (rayExponent hi a : Character) = (rayExponent hj a : Character)
  rw [negativeBoundaryLocalCharacter hi a, negativeBoundaryLocalCharacter hj a]
  abel

end Uniruledness.AbelianCover
