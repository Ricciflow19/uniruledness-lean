import Mathlib.Tactic.Ring
import Uniruledness.AbelianCover.ToricSectionCechEquations
import Uniruledness.AppendixA.ChartUnits

/-!
# Multiplication by a toric section on the affine Čech complex
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]
variable {e : InvariantDivisor} (σ : ToricSection R e)

theorem cechChangeFrame_add (d e : InvariantDivisor) (J : Finset MaximalChart)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J) :
    cechChangeFrame R (d + e) J i j hi hj = cechChangeFrame R d J i j hi hj * cechChangeFrame R e J i j hi hj :=
  divisorTransition_add R d e _ _

def toricCechSectionMulZero (c : ToricCechCochainZero R) : ToricCechCochainZero R :=
  fun i => toricSectionCechEquation R σ {i} i (by simp) * c i

def toricCechSectionMulOne (c : ToricCechCochainOne R) : ToricCechCochainOne R :=
  fun i j => toricSectionCechEquation R σ {i, j} i (by simp) * c i j

def toricCechSectionMulTwo (c : ToricCechCochainTwo R) : ToricCechCochainTwo R :=
  fun i j k => toricSectionCechEquation R σ {i, j, k} i (by simp) * c i j k

def toricCechSectionMulThree (c : ToricCechCochainThree R) : ToricCechCochainThree R :=
  fun i j k l => toricSectionCechEquation R σ {i, j, k, l} i (by simp) * c i j k l

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCechSectionMul_comm_zero (d : InvariantDivisor) (c : ToricCechCochainZero R) :
    toricCechDifferentialZero R (d + e) (toricCechSectionMulZero R σ c) =
      toricCechSectionMulOne R σ (toricCechDifferentialZero R d c) := by
  funext i j
  simp only [toricCechDifferentialZero, toricCechSectionMulZero, toricCechSectionMulOne,
    map_mul, toricSectionCechEquation_restrict, cechChangeFrame_add, Units.val_mul]
  rw [← toricSectionCechEquation_transition R σ {i, j} i j (by simp) (by simp)]
  ring

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCechSectionMul_comm_one (d : InvariantDivisor) (c : ToricCechCochainOne R) :
    toricCechDifferentialOne R (d + e) (toricCechSectionMulOne R σ c) =
      toricCechSectionMulTwo R σ (toricCechDifferentialOne R d c) := by
  funext i j k
  simp only [toricCechDifferentialOne, toricCechSectionMulOne, toricCechSectionMulTwo,
    map_mul, toricSectionCechEquation_restrict, cechChangeFrame_add, Units.val_mul]
  rw [← toricSectionCechEquation_transition R σ {i, j, k} i j (by simp) (by simp)]
  ring

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCechSectionMul_comm_two (d : InvariantDivisor) (c : ToricCechCochainTwo R) :
    toricCechDifferentialTwo R (d + e) (toricCechSectionMulTwo R σ c) =
      toricCechSectionMulThree R σ (toricCechDifferentialTwo R d c) := by
  funext i j k l
  simp only [toricCechDifferentialTwo, toricCechSectionMulTwo, toricCechSectionMulThree,
    map_mul, toricSectionCechEquation_restrict, cechChangeFrame_add, Units.val_mul]
  rw [← toricSectionCechEquation_transition R σ {i, j, k, l} i j (by simp) (by simp)]
  ring

variable [IsDomain R]

theorem toricCechSectionMulTwo_injective (hσ : σ.toTorus ≠ 0) :
    Function.Injective (toricCechSectionMulTwo R σ) := by
  intro c b h
  funext i j k
  letI := chartRing_isDomain R (cechCommonRays {i, j, k})
  exact mul_left_cancel₀ (toricSectionCechEquation_ne_zero R σ hσ {i, j, k} i (by simp))
    (congrFun (congrFun (congrFun h i) j) k)

theorem toricCechSectionMulThree_injective (hσ : σ.toTorus ≠ 0) :
    Function.Injective (toricCechSectionMulThree R σ) := by
  intro c b h
  funext i j k l
  letI := chartRing_isDomain R (cechCommonRays {i, j, k, l})
  exact mul_left_cancel₀ (toricSectionCechEquation_ne_zero R σ hσ {i, j, k, l} i (by simp))
    (congrFun (congrFun (congrFun (congrFun h i) j) k) l)

end

end Uniruledness.AbelianCover
