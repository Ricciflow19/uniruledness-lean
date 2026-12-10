import Uniruledness.AbelianCover.BranchScrollDiagonalCubic

/-!
# Recovering the diagonal cubic from the actual affine chart radicals
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

private theorem branchScrollRecoverX_of_values (a : Fin 4 → K × K) (u x y : K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    branchScrollRecoverX a (branchScrollValue a u x y) = x := by
  apply (div_eq_iff hD).mpr
  unfold branchScrollValue branchScrollMinor
  ring

private theorem branchScrollRecoverY_of_values (a : Fin 4 → K × K) (u x y : K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    branchScrollRecoverY a (branchScrollValue a u x y) = y := by
  apply (div_eq_iff hD).mpr
  unfold branchScrollValue branchScrollMinor
  ring

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the first toric chart, the three radicals with a fourth
coordinate equal to one give a point on the diagonal cubic. Cramer's
rule recovers the scaled chart coordinates from its four cubes. -/
theorem hBranchChartZero_diagonalCubic_of_radicals (p : Fin 3 → K) (r : Fin 3 → K)
    (hD : branchScrollMinor (branchScrollForward (p 1)) 0 1 2 ≠ 0)
    (hd : hBranchChartValue 0 3 p ≠ 0)
    (hr : ∀ i, r i ^ 3 * hBranchChartValue 0 3 p = hBranchChartValue 0 i.castSucc p) :
    let a := branchScrollForward (p 1)
    let d := hBranchChartValue 0 3 p
    let w : Fin 4 → K := Fin.lastCases 1 r
    (∑ i, branchScrollDiagonalCoefficients a i * w i ^ 3 = 0) ∧
      branchScrollRecoverX a (fun i => w i ^ 3) = 1 / d ∧
      branchScrollRecoverY a (fun i => w i ^ 3) = p 0 / d := by
  let a := branchScrollForward (p 1)
  let d := hBranchChartValue 0 3 p
  let w : Fin 4 → K := Fin.lastCases 1 r
  let v := branchScrollValue a (p 2 / d) (1 / d) (p 0 / d)
  have hScaled (i : Fin 4) : v i = hBranchChartValue 0 i p / d := by
    rw [(hBranchChartValue_standardCharts i p).1]
    change p 2 / d + 1 / d * (a i).1 + p 0 / d * (a i).2 =
      (p 2 + 1 * (a i).1 + p 0 * (a i).2) / d
    field_simp [d, hd] <;> ring
  have hv : (fun i => w i ^ 3) = v := by
    funext i
    rw [hScaled]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [w, Fin.lastCases_last, one_pow]
      change (1 : K) = d / d
      exact (div_self hd).symm
    · simp only [w, Fin.lastCases_castSucc]
      exact (eq_div_iff hd).mpr (hr j)
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i, branchScrollDiagonalCoefficients a i * (fun j => w j ^ 3) i) = 0
    rw [hv]
    exact branchScrollValue_diagonalRelation a (p 2 / d) (1 / d) (p 0 / d)
  · rw [hv]
    exact branchScrollRecoverX_of_values a (p 2 / d) (1 / d) (p 0 / d) hD
  · rw [hv]
    exact branchScrollRecoverY_of_values a (p 2 / d) (1 / d) (p 0 / d) hD

end Uniruledness.AbelianCover
