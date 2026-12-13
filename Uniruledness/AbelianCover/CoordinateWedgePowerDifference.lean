import Uniruledness.AbelianCover.CoordinateWedgeSquareDifference

/-!
# Factoring differences of wedge powers of two-forms
-/

namespace Uniruledness.AbelianCover

open Set ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  V [⋀^Fin n]→L[ℝ] ℝ

/-- The even-degree factor in the difference of two positive wedge powers. -/
def coordinateWedgePowerDifferenceFactor (η ξ : Form E 2) : (m : ℕ) → Form E (2 * m)
  | 0 => coordinateTwoFormPower ξ 0
  | m + 1 => coordinateTwoFormPower η (m + 1) +
      coordinateWedgeTwo ξ (coordinateWedgePowerDifferenceFactor η ξ m)

set_option backward.isDefEq.respectTransparency false in
/-- The difference of two wedge powers factors through the difference of
the original two-forms. -/
theorem coordinateTwoFormPower_succ_sub {J : Type*} [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J]
    (basis : Module.Basis J ℝ E) (η ξ : Form E 2) (m : ℕ) :
    coordinateTwoFormPower η (m + 1) - coordinateTwoFormPower ξ (m + 1) =
      coordinateWedgeTwo (η - ξ) (coordinateWedgePowerDifferenceFactor η ξ m) := by
  induction m with
  | zero =>
    change coordinateTwoFormPower η 1 - coordinateTwoFormPower ξ 1 = coordinateTwoFormPower (η - ξ) 1
    rw [coordinateTwoFormPower_one, coordinateTwoFormPower_one, coordinateTwoFormPower_one]
  | succ m ih =>
    let U := coordinateTwoFormPower η (m + 1)
    let V := coordinateTwoFormPower ξ (m + 1)
    let D := η - ξ
    let B := coordinateWedgePowerDifferenceFactor η ξ m
    change coordinateWedgeTwo η U - coordinateWedgeTwo ξ V =
      coordinateWedgeTwoLinearRight D (U + coordinateWedgeTwo ξ B)
    rw [map_add]
    change coordinateWedgeTwo η U - coordinateWedgeTwo ξ V =
      coordinateWedgeTwo D U + coordinateWedgeTwo D (coordinateWedgeTwo ξ B)
    rw [coordinateWedgeTwo_swap basis D ξ B]
    change U - V = coordinateWedgeTwo D B at ih
    rw [← ih]
    have hL : coordinateWedgeTwo D U = coordinateWedgeTwo η U - coordinateWedgeTwo ξ U :=
      (coordinateWedgeTwoLinearLeft U).map_sub η ξ
    have hR : coordinateWedgeTwo ξ (U - V) = coordinateWedgeTwo ξ U - coordinateWedgeTwo ξ V :=
      (coordinateWedgeTwoLinearRight ξ).map_sub U V
    rw [hL, hR]
    abel

theorem coordinateWedgePowerDifferenceFactor_pullback (A : E →L[ℝ] F) (η ξ : Form F 2) (m : ℕ) :
    coordinateWedgePowerDifferenceFactor (η.compContinuousLinearMap A) (ξ.compContinuousLinearMap A) m =
      (coordinateWedgePowerDifferenceFactor η ξ m).compContinuousLinearMap A := by
  induction m with
  | zero => exact coordinateTwoFormPower_pullback A ξ 0
  | succ m ih =>
    rw [coordinateWedgePowerDifferenceFactor, coordinateWedgePowerDifferenceFactor, ih,
      coordinateTwoFormPower_pullback, coordinateWedgeTwo_pullback]
    let L : Form F (2 * (m + 1)) →ₗ[ℝ] Form E (2 * (m + 1)) := compContinuousLinearMapₗ A
    exact (L.map_add _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The factor in the wedge power difference is smooth and closed
whenever both original two-forms are smooth and closed. -/
theorem coordinateWedgePowerDifferenceFactor_smooth_closed [HasContDiffBump E]
    {U : Set E} (hU : IsOpen U) (η ξ : E → Form E 2)
    (hη : ContDiffOn ℝ ∞ η U) (hξ : ContDiffOn ℝ ∞ ξ U)
    (hηD : ∀ x ∈ U, extDeriv η x = 0) (hξD : ∀ x ∈ U, extDeriv ξ x = 0) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun x => coordinateWedgePowerDifferenceFactor (η x) (ξ x) m) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateWedgePowerDifferenceFactor (η y) (ξ y) m) x = 0 := by
  induction m with
  | zero => exact coordinateTwoFormPower_smooth_closed_of_closed hU ξ hξ hξD 0
  | succ m ih =>
    have hηP := coordinateTwoFormPower_smooth_closed_of_closed hU η hη hηD (m + 1)
    have hW := coordinateWedgeTwo_smooth_closed_of_closed hU ξ
      (fun x => coordinateWedgePowerDifferenceFactor (η x) (ξ x) m) hξ hξD ih.1 ih.2
    refine ⟨hηP.1.add hW.1, fun x hx => ?_⟩
    change extDeriv (fun y => coordinateTwoFormPower (η y) (m + 1) +
      coordinateWedgeTwo (ξ y) (coordinateWedgePowerDifferenceFactor (η y) (ξ y) m)) x = 0
    have hA := (hηP.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hB := (hW.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [extDeriv_fun_add hA hB, hηP.2 x hx, hW.2 x hx, add_zero]

end

end Uniruledness.AbelianCover
