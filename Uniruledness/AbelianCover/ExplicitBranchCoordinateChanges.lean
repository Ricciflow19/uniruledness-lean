import Mathlib.Tactic.FieldSimp
import Uniruledness.AbelianCover.ExplicitBranchChartDifferentials
import Uniruledness.AbelianCover.BranchScrollActiveDifferentials

/-!
# Tangent coordinate changes for the explicit branch equations
-/

namespace Uniruledness.AbelianCover

open Matrix

variable {K : Type*} [Field K] [CharZero K]

def branchChartChangeSecond : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

def branchChartChangeThird : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

def branchChartChangeFirst (p : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 1; 1, 0, 0; p 1, p 0, 0]

def branchChartChangeForward (p : Fin 3 → K) (yProduct : Bool) : Matrix (Fin 3) (Fin 3) K :=
  !![0, (p 2)⁻¹, -p 1 / p 2 ^ 2;
      p 2 ^ 2, 0, 2 * p 0 * p 2;
      if yProduct then p 2 else 0, 0, if yProduct then p 0 else 1]

def branchChartChangeReverse (p : Fin 3 → K) (yProduct : Bool) : Matrix (Fin 3) (Fin 3) K :=
  !![0, -p 2 / p 1 ^ 2, (p 1)⁻¹;
      p 1 ^ 2, 2 * p 0 * p 1, 0;
      if yProduct then p 1 else 0, if yProduct then p 0 else 1, 0]

theorem branchChartChange_standard_det (p : Fin 3 → K) :
    (branchChartChangeSecond (K := K)).det = -1 ∧
    (branchChartChangeThird (K := K)).det = 1 ∧ (branchChartChangeFirst p).det = p 0 := by
  norm_num [branchChartChangeSecond, branchChartChangeThird, branchChartChangeFirst, det_fin_three]

theorem branchChartChangeForward_det (p : Fin 3 → K) (yProduct : Bool) (h : p 2 ≠ 0) :
    (branchChartChangeForward p yProduct).det = if yProduct then p 0 * p 2 else -p 2 := by
  cases yProduct <;> norm_num [branchChartChangeForward, det_fin_three] <;> field_simp <;> ring

theorem branchChartChangeReverse_det (p : Fin 3 → K) (yProduct : Bool) (h : p 1 ≠ 0) :
    (branchChartChangeReverse p yProduct).det = if yProduct then -(p 0 * p 1) else p 1 := by
  cases yProduct <;> norm_num [branchChartChangeReverse, det_fin_three] <;> field_simp <;> ring

set_option maxHeartbeats 3500000 in
theorem hBranchChartGradient_standardCharts (b : Fin 4) (p : Fin 3 → K) :
    hBranchChartGradient 0 b p = branchScrollGradSecond (branchScrollForward (p 1))
      (branchScrollForwardVelocity (p 1)) (p 0) b ᵥ* branchChartChangeSecond ∧
    hBranchChartGradient 1 b p = branchScrollGradSecond (branchScrollReverse (p 1))
      (branchScrollReverseVelocity (p 1)) (p 0) b ᵥ* branchChartChangeSecond ∧
    hBranchChartGradient 2 b p = branchScrollGradThird (branchScrollForward (p 1))
      (branchScrollForwardVelocity (p 1)) (p 0) b ᵥ* branchChartChangeThird ∧
    hBranchChartGradient 3 b p = branchScrollGradThird (branchScrollReverse (p 1))
      (branchScrollReverseVelocity (p 1)) (p 0) b ᵥ* branchChartChangeThird ∧
    hBranchChartGradient 4 b p = branchScrollGradFirst (branchScrollForward (p 2))
      (branchScrollForwardVelocity (p 2)) (p 0) (p 0 * p 1) b ᵥ* branchChartChangeFirst p ∧
    hBranchChartGradient 5 b p = branchScrollGradFirst (branchScrollReverse (p 2))
      (branchScrollReverseVelocity (p 2)) (p 0) (p 0 * p 1) b ᵥ* branchChartChangeFirst p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> fin_cases b <;>
    norm_num [hBranchChartGradient, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, branchScrollGradFirst, branchScrollGradSecond, branchScrollGradThird,
      branchScrollForward, branchScrollForwardVelocity, branchScrollReverse,
      branchScrollReverseVelocity, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      branchChartChangeFirst, branchChartChangeSecond, branchChartChangeThird] <;> ring

set_option maxHeartbeats 3500000 in
theorem hBranchChartGradient_exceptional_forward (b : Fin 4) (p : Fin 3 → K) (h : p 2 ≠ 0) :
    hBranchChartGradient 6 b p = branchScrollGradFirst (branchScrollForward (p 1 / p 2))
      (branchScrollForwardVelocity (p 1 / p 2)) (p 0 * p 2 ^ 2) (p 0 * p 2) b ᵥ*
      branchChartChangeForward p true ∧
    hBranchChartGradient 7 b p = branchScrollGradFirst (branchScrollForward (p 1 / p 2))
      (branchScrollForwardVelocity (p 1 / p 2)) (p 0 * p 2 ^ 2) (p 2) b ᵥ*
      branchChartChangeForward p false := by
  constructor <;> funext j <;> fin_cases j <;> fin_cases b <;>
    norm_num [hBranchChartGradient, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, branchScrollGradFirst, branchScrollForward, branchScrollForwardVelocity,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three, branchChartChangeForward] <;> field_simp <;> ring

set_option maxHeartbeats 3500000 in
theorem hBranchChartGradient_exceptional_reverse (b : Fin 4) (p : Fin 3 → K) (h : p 1 ≠ 0) :
    hBranchChartGradient 6 b p = branchScrollGradFirst (branchScrollReverse (p 2 / p 1))
      (branchScrollReverseVelocity (p 2 / p 1)) (p 0 * p 1 ^ 2) (p 0 * p 1) b ᵥ*
      branchChartChangeReverse p true ∧
    hBranchChartGradient 7 b p = branchScrollGradFirst (branchScrollReverse (p 2 / p 1))
      (branchScrollReverseVelocity (p 2 / p 1)) (p 0 * p 1 ^ 2) (p 1) b ᵥ*
      branchChartChangeReverse p false := by
  constructor <;> funext j <;> fin_cases j <;> fin_cases b <;>
    norm_num [hBranchChartGradient, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, branchScrollGradFirst, branchScrollReverse, branchScrollReverseVelocity,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three, branchChartChangeReverse] <;> field_simp <;> ring

end Uniruledness.AbelianCover
