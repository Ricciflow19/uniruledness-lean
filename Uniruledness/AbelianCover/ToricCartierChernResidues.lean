import Uniruledness.AbelianCover.ToricCartierChernLogFrame
import Uniruledness.AbelianCover.ToricUntwistedCotangentCechHOne

/-!
# The constant boundary residues of a toric Cartier Chern lift
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private theorem rayLogCoordinates (m : Character) :
    (fun r : Fin 3 => rayPairing (![0, 2, 3] r) m) = m := by
  funext r
  fin_cases r <;> simp [rayPairing, ray, v0, v2, v3]

private theorem toricConstantResidueMap_negCharacter (m : Character) (a : Fin 6) :
    toricConstantResidueMap K (fun r => -(m r : K)) a = -(rayPairing a m : K) := by
  change ((ray a).x : K) * -(m 0 : K) + ((ray a).y : K) * -(m 1 : K) +
    ((ray a).z : K) * -(m 2 : K) = _
  simp only [rayPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_add, Int.cast_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- On each maximal chart, the logarithmic Chern lift has residue
equal to the negative of the corresponding Cartier coefficient. -/
theorem toricCartierChernLogLift_residue (d : InvariantDivisor) (i : MaximalChart)
    (a : cechCommonRays ({i} : Finset MaximalChart)) :
    toricLogResidueCechRZero K (toricCartierChernLogLift K d) i a =
      algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a.val) (-(d a : K)) := by
  let m := divisorLocalCharacter d i
  have hNeg : (fun r : Fin 3 => -(rayPairing (![0, 2, 3] r) m : K)) = fun r => -(m r : K) :=
    congrArg (fun c : Character => fun r => -(c r : K)) (rayLogCoordinates m)
  change toricStandardLogResidue K a.property
    (fun r => algebraMap K (ChartRing K (cechCommonRays {i}))
      (-(rayPairing (![0, 2, 3] r) m : K))) = _
  rw [toricStandardLogResidue_constant K a.property, hNeg]
  have ha : a.val ∈ chartFacets i :=
    mem_cechCommonRays.mp a.property i (Finset.mem_singleton_self i)
  rw [toricConstantResidueMap_negCharacter, divisorLocalCharacter_pairing d i ha]

end

end Uniruledness.AbelianCover
