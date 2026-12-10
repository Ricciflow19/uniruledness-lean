import Uniruledness.AbelianCover.ToricCartierChernCocycles

/-!
# Cartier Chern cocycles in logarithmic coordinates
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential

noncomputable section

variable (K : Type*) [Field K]

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the logarithmic differential of a torus monomial reads
its character pairing in the specified ray direction. -/
theorem toricRayCotangent_unitDLog_characterUnit {s : Finset (Fin 6)}
    (m : Character) (hm : ∀ a ∈ s, rayPairing a m = 0) (a : Fin 6) :
    toricRayCotangent K s a (unitDLog K (characterUnit K m hm)) =
      (rayPairing a m : ChartRing K s) := by
  let u := characterUnit K m hm
  have hu : toricRayDerivation K s a (u : ChartRing K s) =
      algebraMap K (ChartRing K s) (rayPairing a m : K) * (u : ChartRing K s) := by
    rw [← Algebra.smul_def, show (u : ChartRing K s) = _ from characterUnit_val K m hm,
      toricRayDerivation_single, AddMonoidAlgebra.smul_single', smul_eq_mul, mul_one]
  change toricRayCotangent K s a (unitDLog K u) = _
  rw [unitDLog, map_smul, toricRayCotangent_D, hu, map_intCast, smul_eq_mul]
  calc
    _ = (↑u⁻¹ * (u : ChartRing K s)) * (rayPairing a m : ChartRing K s) := by ring
    _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private def standardLogRay : Fin 3 → Fin 6 := ![0, 2, 3]

private theorem toricStandardLogCotangent_coordinate (s : Finset (Fin 6))
    (x : Ω[ChartRing K s⁄K]) (r : Fin 3) :
    toricStandardLogCotangent K s x r = toricRayCotangent K s (standardLogRay r) x := by
  fin_cases r <;> rfl

/-- The local logarithmic lift with residue the negative of each
Cartier coefficient. -/
def toricCartierChernLogLift (d : InvariantDivisor) : Fin 3 → ToricCechCochainZero K :=
  fun r i => algebraMap K (ChartRing K (cechCommonRays {i}))
    (-(rayPairing (standardLogRay r) (divisorLocalCharacter d i) : K))

private theorem toricChernZeroFrame (J : Finset MaximalChart) (i j : MaximalChart)
    (hi : i ∈ J) (hj : j ∈ J) : cechChangeFrame K 0 J i j hi hj = 1 := by
  have h (i : MaximalChart) : divisorLocalCharacter (0 : InvariantDivisor) i = 0 :=
    divisorLocalCharacter_eq_of_zero_on_chart _ i (fun _ _ => rfl)
  unfold cechChangeFrame divisorTransition
  exact characterUnit_eq_one_of_zero K _ (by rw [h, h, sub_self]) _

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the logarithmic complex, the Chern cocycle is the coboundary
of the local logarithmic lifts of the Cartier coefficients. -/
theorem toricCartierChernCochain_logBoundary (d : InvariantDivisor) :
    toricRegularCotangentFrameOne K (toricCartierChernCochain K d) =
      toricLogCechDZero K 0 (toricCartierChernLogLift K d) := by
  funext r i j
  let a := standardLogRay r
  let U := ({i, j} : Finset MaximalChart)
  let hᵢ : ({i} : Finset MaximalChart) ⊆ U := by simp [U]
  let hⱼ : ({j} : Finset MaximalChart) ⊆ U := by simp [U]
  change toricStandardLogCotangent K (cechCommonRays U)
      (unitDLog K (cechChangeFrame K d U i j (by simp [U]) (by simp [U]))) r =
    (cechChangeFrame K 0 U i j (by simp [U]) (by simp [U]) : ChartRing K (cechCommonRays U)) *
      restrictCechFace K hⱼ (toricCartierChernLogLift K d r j) -
      restrictCechFace K hᵢ (toricCartierChernLogLift K d r i)
  rw [toricStandardLogCotangent_coordinate, toricChernZeroFrame, Units.val_one, one_mul]
  unfold cechChangeFrame divisorTransition
  rw [toricRayCotangent_unitDLog_characterUnit]
  simp only [toricCartierChernLogLift, (restrictCechFace K hⱼ).commutes,
    (restrictCechFace K hᵢ).commutes, map_neg, map_intCast, map_sub]
  abel

end

end Uniruledness.AbelianCover
