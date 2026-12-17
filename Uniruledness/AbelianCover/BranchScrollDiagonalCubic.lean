import Uniruledness.AbelianCover.ExplicitBranchScrollCharts
import Uniruledness.AbelianCover.FermatCubicSecants

/-!
# Diagonal cubic equations for the branch fibers
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

section Ring

variable {K : Type*} [CommRing K]

/-- Signed maximal minors of the four branch linear forms. -/
def branchScrollDiagonalCoefficients (a : Fin 4 → K × K) : Fin 4 → K :=
  ![-branchScrollMinor a 1 2 3, branchScrollMinor a 0 2 3,
    -branchScrollMinor a 0 1 3, branchScrollMinor a 0 1 2]

theorem branchScrollValue_diagonalRelation (a : Fin 4 → K × K) (u x y : K) :
    ∑ i, branchScrollDiagonalCoefficients a i * branchScrollValue a u x y i = 0 := by
  simp [Fin.sum_univ_four, branchScrollDiagonalCoefficients, branchScrollMinor, branchScrollValue]
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

def branchScrollRecoverX (a : Fin 4 → K × K) (v : Fin 4 → K) : K :=
  ((v 1 - v 0) * ((a 2).2 - (a 0).2) - (v 2 - v 0) * ((a 1).2 - (a 0).2)) /
    branchScrollMinor a 0 1 2

def branchScrollRecoverY (a : Fin 4 → K × K) (v : Fin 4 → K) : K :=
  (((a 1).1 - (a 0).1) * (v 2 - v 0) - ((a 2).1 - (a 0).1) * (v 1 - v 0)) /
    branchScrollMinor a 0 1 2

/-- Invert three branch linear forms by Cramer's rule. The relation
between the four forms then recovers the fourth value. -/
theorem branchScrollValue_recover (a : Fin 4 → K × K) (v : Fin 4 → K)
    (hD : branchScrollMinor a 0 1 2 ≠ 0)
    (hv : ∑ i, branchScrollDiagonalCoefficients a i * v i = 0) :
    let x := branchScrollRecoverX a v
    let y := branchScrollRecoverY a v
    let u := v 0 - x * (a 0).1 - y * (a 0).2
    ∀ i, branchScrollValue a u x y i = v i := by
  let D := branchScrollMinor a 0 1 2
  let x := branchScrollRecoverX a v
  let y := branchScrollRecoverY a v
  let u := v 0 - x * (a 0).1 - y * (a 0).2
  have hx : D * x =
      (v 1 - v 0) * ((a 2).2 - (a 0).2) - (v 2 - v 0) * ((a 1).2 - (a 0).2) := by
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ hD)
  have hy : D * y =
      ((a 1).1 - (a 0).1) * (v 2 - v 0) - ((a 2).1 - (a 0).1) * (v 1 - v 0) := by
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ hD)
  have h₀ : branchScrollValue a u x y 0 = v 0 := by
    unfold branchScrollValue u
    ring
  have h₁ : branchScrollValue a u x y 1 = v 1 := by
    apply mul_left_cancel₀ hD
    change D * (u + x * (a 1).1 + y * (a 1).2) = D * v 1
    dsimp only [u, D, branchScrollMinor] at hx hy ⊢
    linear_combination ((a 1).1 - (a 0).1) * hx + ((a 1).2 - (a 0).2) * hy
  have h₂ : branchScrollValue a u x y 2 = v 2 := by
    apply mul_left_cancel₀ hD
    change D * (u + x * (a 2).1 + y * (a 2).2) = D * v 2
    dsimp only [u, D, branchScrollMinor] at hx hy ⊢
    linear_combination ((a 2).1 - (a 0).1) * hx + ((a 2).2 - (a 0).2) * hy
  have h₃ : branchScrollValue a u x y 3 = v 3 := by
    apply mul_left_cancel₀ hD
    let d := branchScrollDiagonalCoefficients a
    have h : d 0 * branchScrollValue a u x y 0 + d 1 * branchScrollValue a u x y 1 +
        d 2 * branchScrollValue a u x y 2 + d 3 * branchScrollValue a u x y 3 = 0 := by
      simpa only [Fin.sum_univ_four] using branchScrollValue_diagonalRelation a u x y
    have h' : d 0 * v 0 + d 1 * v 1 + d 2 * v 2 + d 3 * v 3 = 0 := by
      simpa only [Fin.sum_univ_four] using hv
    have hD' : d 3 = D := rfl
    rw [hD'] at h h'
    rw [h₀, h₁, h₂] at h
    change D * branchScrollValue a u x y 3 = D * v 3
    linear_combination h - h'
  change ∀ i : Fin 4, branchScrollValue a u x y i = v i
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem branchScrollDiagonal_toFermat (a : Fin 4 → K × K) (v r : Fin 4 → K)
    (hr : ∀ i, r i ^ 3 = branchScrollDiagonalCoefficients a i) :
    fermatCubic (fun i => r i * v i) = 0 ↔
      ∑ i, branchScrollDiagonalCoefficients a i * v i ^ 3 = 0 := by
  simp only [fermatCubic, mul_pow, hr]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the first toric chart the ratios of a diagonal cubic point
give the three actual branch radicals, when the recovered chart
coordinate and the denominator are nonzero. -/
theorem hBranchChartZero_radicals_of_diagonalCubic (t : K) (w : Fin 4 → K)
    (hD : branchScrollMinor (branchScrollForward t) 0 1 2 ≠ 0)
    (hw : ∑ i, branchScrollDiagonalCoefficients (branchScrollForward t) i * w i ^ 3 = 0)
    (hx : branchScrollRecoverX (branchScrollForward t) (fun i => w i ^ 3) ≠ 0) (h₃ : w 3 ≠ 0) :
    ∃ p : Fin 3 → K, p 1 = t ∧ hBranchChartValue 0 3 p ≠ 0 ∧
      ∀ i : Fin 3, (w i.castSucc / w 3) ^ 3 * hBranchChartValue 0 3 p =
        hBranchChartValue 0 i.castSucc p := by
  let a := branchScrollForward t
  let v (i : Fin 4) := w i ^ 3
  let x := branchScrollRecoverX a v
  let y := branchScrollRecoverY a v
  let u := v 0 - x * (a 0).1 - y * (a 0).2
  let p : Fin 3 → K := ![y / x, t, u / x]
  have h := branchScrollValue_recover a v hD hw
  have hChart (i : Fin 4) : hBranchChartValue 0 i p = v i / x := by
    rw [(hBranchChartValue_standardCharts i p).1]
    change branchScrollValue a (u / x) 1 (y / x) i = v i / x
    apply (mul_left_cancel₀ hx)
    have hValue : branchScrollValue a u x y i = v i := h i
    have hU : x * (u / x) = u := (mul_comm _ _).trans (div_mul_cancel₀ _ hx)
    have hY : x * (y / x) = y := (mul_comm _ _).trans (div_mul_cancel₀ _ hx)
    have hV : x * (v i / x) = v i := (mul_comm _ _).trans (div_mul_cancel₀ _ hx)
    unfold branchScrollValue at hValue ⊢
    linear_combination hValue + hU + (a i).2 * hY - hV
  refine ⟨p, rfl, ?_, fun i => ?_⟩
  · rw [hChart]
    exact div_ne_zero (pow_ne_zero 3 h₃) hx
  · rw [hChart, hChart]
    dsimp only [v]
    rw [div_pow]
    field_simp [hx, h₃]

end Uniruledness.AbelianCover
