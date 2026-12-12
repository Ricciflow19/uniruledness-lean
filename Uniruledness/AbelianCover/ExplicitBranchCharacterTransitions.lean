import Uniruledness.AbelianCover.BranchFrameChange
import Uniruledness.AbelianCover.ExplicitBranchSections

/-!
# Character coordinates on overlaps of the explicit branch charts
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [CommRing K]

private theorem divisorTransition_zero {i j : MaximalChart} {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    divisorTransition K (0 : InvariantDivisor) hi hj = 1 := by
  have h (i : MaximalChart) : divisorLocalCharacter (0 : InvariantDivisor) i = 0 :=
    divisorLocalCharacter_eq_of_zero_on_chart _ i (fun _ _ => rfl)
  unfold divisorTransition
  exact characterUnit_eq_one_of_zero K _ (by rw [h, h, sub_self]) _

/-- A positive tensor power raises the Cartier transition to the same power. -/
theorem divisorTransition_nsmul (d : InvariantDivisor) {i j : MaximalChart}
    {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) (n : ℕ) :
    divisorTransition K (n • d) hi hj = divisorTransition K d hi hj ^ n := by
  induction n with
  | zero => simp [divisorTransition_zero]
  | succ n ih => rw [succ_nsmul, divisorTransition_add, ih, pow_succ]

private theorem divisorTransition_neg (d : InvariantDivisor) {i j : MaximalChart}
    {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    divisorTransition K (-d) hi hj = (divisorTransition K d hi hj)⁻¹ := by
  have h : divisorTransition K d hi hj * divisorTransition K (-d) hi hj = 1 := by
    rw [← divisorTransition_add, add_neg_cancel, divisorTransition_zero]
  calc
    _ = (divisorTransition K d hi hj)⁻¹ *
        (divisorTransition K d hi hj * divisorTransition K (-d) hi hj) := by simp
    _ = _ := by rw [h, mul_one]

/-- The character of degree `k` has Cartier divisor `-k D₅`. -/
def branchCharacterDivisor (a : CoverCharacter) : InvariantDivisor :=
  -(characterDegree a • boundaryDivisor 5)

theorem branchCharacterDivisor_eq_lift (a : CoverCharacter) :
    branchCharacterDivisor a = liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩ := by
  funext i
  fin_cases i <;> simp [branchCharacterDivisor, liftCoordinates, boundaryDivisor, nsmul_eq_mul]

theorem branchCharacterDivisor_transition (a : CoverCharacter) {i j : MaximalChart}
    {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    divisorTransition K (branchCharacterDivisor a) hi hj =
      (divisorTransition K (boundaryDivisor 5) hi hj)⁻¹ ^ characterDegree a := by
  rw [branchCharacterDivisor, divisorTransition_neg, divisorTransition_nsmul, inv_pow]

/-- The branch section coefficients in the chosen frame of the affine chart. -/
def hBranchChartSections (i : MaximalChart) : Fin 4 → ChartRing K (chartFacets i) :=
  fun b => (hBranchSection K b).onChart i

/-- The four restricted branch polynomials all change by the same Cartier unit. -/
theorem hBranchChartSections_overlap (i j : MaximalChart) :
    scaleBranchSections
      ((restrictChartRing K (Finset.inter_subset_right :
        chartFacets i ∩ chartFacets j ⊆ chartFacets j)) ∘ hBranchChartSections K j)
      (divisorTransition K (boundaryDivisor 5) Finset.inter_subset_left Finset.inter_subset_right) =
    (restrictChartRing K Finset.inter_subset_left) ∘ hBranchChartSections K i := by
  funext b
  exact (hBranchSection K b).compatible i j

/-- Restrict from chart `j` to the common face and express the result in the frame of `i`. -/
def hBranchOverlapFromRight (i j : MaximalChart)
    (x : BranchAlgebra (hBranchChartSections K j)) :
    BranchAlgebra ((restrictChartRing K (Finset.inter_subset_left :
      chartFacets i ∩ chartFacets j ⊆ chartFacets i)) ∘ hBranchChartSections K i) :=
  branchFrameEquiv _
    (divisorTransition K (boundaryDivisor 5) Finset.inter_subset_left Finset.inter_subset_right)
    (branchAlgebraMap (restrictChartRing K Finset.inter_subset_right).toRingHom _ x)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchOverlapFromRight_coordinate (i j : MaximalChart)
    (x : BranchAlgebra (hBranchChartSections K j)) (a : CoverCharacter) :
    branchAlgebraCoordinates _ (hBranchOverlapFromRight K i j x) a =
      (divisorTransition K (branchCharacterDivisor a) (Finset.inter_subset_left :
        chartFacets i ∩ chartFacets j ⊆ chartFacets i) Finset.inter_subset_right :
        ChartRing K (chartFacets i ∩ chartFacets j)) *
      restrictChartRing K Finset.inter_subset_right (branchAlgebraCoordinates _ x a) := by
  let f := (restrictChartRing K (Finset.inter_subset_right :
    chartFacets i ∩ chartFacets j ⊆ chartFacets j)).toRingHom
  let s := hBranchChartSections K j
  let v := divisorTransition K (boundaryDivisor 5) (Finset.inter_subset_left :
    chartFacets i ∩ chartFacets j ⊆ chartFacets i) Finset.inter_subset_right
  have hPow (u : (ChartRing K (chartFacets i ∩ chartFacets j))ˣ) (n : ℕ) :
      (↑(u ^ n) : ChartRing K (chartFacets i ∩ chartFacets j)) =
        (u : ChartRing K (chartFacets i ∩ chartFacets j)) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
  change branchAlgebraCoordinates (scaleBranchSections (f ∘ s) v)
    (branchFrameEquiv (f ∘ s) v (branchAlgebraMap f s x)) a = _
  rw [branchFrameEquiv_coordinate, branchAlgebraMap_coordinate f s,
    branchCharacterDivisor_transition, hPow] <;> rfl

private theorem hBranchOverlapFromLeft_coordinate (i j : MaximalChart)
    (x : BranchAlgebra (hBranchChartSections K i)) (a : CoverCharacter) :
    branchAlgebraCoordinates ((restrictChartRing K (Finset.inter_subset_left :
      chartFacets i ∩ chartFacets j ⊆ chartFacets i)) ∘ hBranchChartSections K i)
        (branchAlgebraMap (restrictChartRing K Finset.inter_subset_left).toRingHom _ x) a =
      restrictChartRing K Finset.inter_subset_left (branchAlgebraCoordinates _ x a) :=
  branchAlgebraMap_coordinate _ _ _ _

/-- A compatible family of chart elements in the explicit character algebra. -/
structure HBranchChartFamily where
  onChart (i : MaximalChart) : BranchAlgebra (hBranchChartSections K i)
  compatible (i j : MaximalChart) :
    hBranchOverlapFromRight K i j (onChart j) =
      branchAlgebraMap (restrictChartRing K (Finset.inter_subset_left :
        chartFacets i ∩ chartFacets j ⊆ chartFacets i)).toRingHom _ (onChart i)

private theorem hBranchChartFamily_ext {x y : HBranchChartFamily K}
    (h : x.onChart = y.onChart) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem toricSection_ext {d : InvariantDivisor} {s t : ToricSection K d}
    (h : s.onChart = t.onChart) : s = t := by
  cases s
  cases t
  cases h
  rfl

private def branchChartCoordinateEquiv (i : MaximalChart) :
    BranchAlgebra (hBranchChartSections K i) ≃ (CoverCharacter → ChartRing K (chartFacets i)) :=
  (branchAlgebraCoordinates (hBranchChartSections K i)).toEquiv.trans Finsupp.equivFunOnFinite

/-- Compatible chart families decompose into the sections of their character divisors. -/
def hBranchChartFamilyEquiv : HBranchChartFamily K ≃
    ((a : CoverCharacter) → ToricSection K (branchCharacterDivisor a)) where
  toFun x a :=
    { onChart := fun i => branchAlgebraCoordinates _ (x.onChart i) a
      compatible := fun i j => by
        have h := congrArg (fun y => branchAlgebraCoordinates _ y a) (x.compatible i j)
        rwa [hBranchOverlapFromRight_coordinate, hBranchOverlapFromLeft_coordinate] at h }
  invFun σ := by
    let x (i : MaximalChart) : BranchAlgebra (hBranchChartSections K i) :=
      (branchChartCoordinateEquiv K i).symm (fun a => (σ a).onChart i)
    have hx (i : MaximalChart) (a : CoverCharacter) :
        branchAlgebraCoordinates _ (x i) a = (σ a).onChart i := by
      exact congrFun ((branchChartCoordinateEquiv K i).apply_symm_apply (fun b => (σ b).onChart i)) a
    refine ⟨x, fun i j => ?_⟩
    apply (branchAlgebraCoordinates _).injective
    apply Finsupp.ext
    intro a
    simpa only [hBranchOverlapFromRight_coordinate, hBranchOverlapFromLeft_coordinate, hx] using
      (σ a).compatible i j
  left_inv x := by
    apply hBranchChartFamily_ext
    funext i
    exact (branchChartCoordinateEquiv K i).symm_apply_apply (x.onChart i)
  right_inv σ := by
    funext a
    apply toricSection_ext
    funext i
    exact congrFun ((branchChartCoordinateEquiv K i).apply_symm_apply (fun b => (σ b).onChart i)) a

end

end Uniruledness.AbelianCover
