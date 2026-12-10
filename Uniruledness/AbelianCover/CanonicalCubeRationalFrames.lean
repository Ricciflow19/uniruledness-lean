import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCommonFrame

/-!
# Rational frame transitions for the cubed canonical correction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalCubeBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev canonicalCoefficients : InvariantDivisor := fun _ => -1

/-- The divisor giving the cubed Riemann–Hurwitz correction. -/
def canonicalCubeBaseDivisor : InvariantDivisor :=
  (3 : ℕ) • canonicalCoefficients + (8 : ℕ) • boundaryDivisor 5

theorem canonicalCubeBaseDivisor_coordinates :
    classCoordinates canonicalCubeBaseDivisor = ⟨-3, 0, 2⟩ := by
  decide

private theorem commonCartierFrame_add (d e : InvariantDivisor) (i : MaximalChart) :
    toricFunctionFieldCartierFrame K (d + e) i =
      toricFunctionFieldCartierFrame K d i * toricFunctionFieldCartierFrame K e i := by
  simp only [toricFunctionFieldCartierFrame, divisorTransition_add, map_mul]

private theorem commonCartierFrame_nsmul (n : ℕ) (d : InvariantDivisor) (i : MaximalChart) :
    toricFunctionFieldCartierFrame K (n • d) i = (toricFunctionFieldCartierFrame K d i) ^ n := by
  induction n with
  | zero =>
    have h : principalCharacterCoefficients (0 : Character) = 0 := by
      funext a
      simp [principalCharacterCoefficients]
    rw [zero_nsmul, pow_zero, ← h, toricFunctionFieldCartierFrame, divisorTransition_principal, map_one]
  | succ n ih =>
    rw [succ_nsmul, commonCartierFrame_add, ih, pow_succ]

private def branchEquationProduct (i : MaximalChart) : F K :=
  ∏ b : Fin 4, hBranchFunctionFieldValue K i b

private theorem branchEquationProduct_nonzero (i : MaximalChart) :
    branchEquationProduct K i ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun b _ => hBranchFunctionFieldValue_ne_zero K i b)

set_option backward.isDefEq.respectTransparency false in
private theorem branchEquationProduct_reframe (i : MaximalChart) :
    (toricFunctionFieldCartierFrame K (boundaryDivisor 5) i : F K) ^ 4 *
        branchEquationProduct K i = branchEquationProduct K 0 := by
  let g := (toricFunctionFieldCartierFrame K (boundaryDivisor 5) i : F K)
  have h (b : Fin 4) : g * hBranchFunctionFieldValue K i b = hBranchFunctionFieldValue K 0 b := by
    have h₀ := congrFun (hBranchFunctionFieldValue_transition K 0 i) b
    change (hBranchGenericTransition K 0 i : F K) * hBranchFunctionFieldValue K i b = _ at h₀
    simpa only [g, toricFunctionFieldCartierFrame_eq_transition, hBranchGenericTransition] using h₀
  unfold branchEquationProduct
  calc
    g ^ 4 * (∏ b : Fin 4, hBranchFunctionFieldValue K i b) =
        ∏ b : Fin 4, g * hBranchFunctionFieldValue K i b := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := Finset.prod_congr rfl (fun b _ => h b)

/-- The rational cube of the canonical frame corrected by the four
cubic branch equations, with the canonical frame normalized at chart zero. -/
def canonicalCubeRationalFrame (i : MaximalChart) : F K :=
  (toricFunctionFieldCartierFrame K canonicalCoefficients i : F K) ^ 3 /
    (branchEquationProduct K i) ^ 2

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch correction contributes eight copies of the branch line
bundle to the transition of the cubed rational canonical frame. -/
theorem canonicalCubeRationalFrame_common (i : MaximalChart) :
    canonicalCubeRationalFrame K i =
      (toricFunctionFieldCartierFrame K canonicalCubeBaseDivisor i : F K) /
        (branchEquationProduct K 0) ^ 2 := by
  have h := branchEquationProduct_reframe K i
  let a := (toricFunctionFieldCartierFrame K canonicalCoefficients i : F K)
  let u := (toricFunctionFieldCartierFrame K (boundaryDivisor 5) i : F K)
  let p := branchEquationProduct K i
  have hu : u ≠ 0 := Units.ne_zero _
  have hp : p ≠ 0 := branchEquationProduct_nonzero K i
  rw [canonicalCubeRationalFrame, canonicalCubeBaseDivisor, commonCartierFrame_add,
    commonCartierFrame_nsmul, commonCartierFrame_nsmul, Units.val_mul]
  simp only [Units.val_pow_eq_pow_val]
  change a ^ 3 / p ^ 2 = (a ^ 3 * u ^ 8) / (branchEquationProduct K 0) ^ 2
  rw [← h]
  apply (div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hu) hp))).mpr
  ring

/-- The corrected rational frames transform by the Cartier unit of the
base divisor on every common affine face. -/
theorem canonicalCubeRationalFrame_transition (s : FanFace) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    canonicalCubeRationalFrame K j =
      branchLogFaceFieldMap K s (divisorTransition K canonicalCubeBaseDivisor hi hj) *
        canonicalCubeRationalFrame K i := by
  let g := branchLogFaceFieldMap K s (divisorTransition K canonicalCubeBaseDivisor hi hj)
  have h := congrArg Units.val
    (toricFunctionFieldCartierFrame_transition K canonicalCubeBaseDivisor s i j hi hj)
  change (toricFunctionFieldCartierFrame K canonicalCubeBaseDivisor i : F K) * g =
    (toricFunctionFieldCartierFrame K canonicalCubeBaseDivisor j : F K) at h
  rw [canonicalCubeRationalFrame_common K j, canonicalCubeRationalFrame_common K i, ← h]
  change (_ * g) / _ = g * (_ / _)
  rw [mul_comm _ g, mul_div_assoc]

end

end Uniruledness.AbelianCover
