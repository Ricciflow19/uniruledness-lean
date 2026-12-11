import Uniruledness.AbelianCover.PuncturedComplexDiskAngleLift
import Uniruledness.AbelianCover.ToricBranchLineRectangle

/-!
# The four winding coordinates of the rectangular meridians
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

private abbrev X := toricBranchLinePunctured
private abbrev cuts := toricBranchLineRectangleCuts

private theorem bottom_ne_zero : (-6 : ℝ) ≠ 0 := by norm_num
private theorem top_ne_zero : (6 : ℝ) ≠ 0 := by norm_num

def toricBranchLineRectangleCellBase (j : Fin 4) : X :=
  toricBranchLineRectangleVerticalPoint j.castSucc (-6)

def toricBranchLineRectangleCellBottom (j : Fin 4) :
    Path (toricBranchLineRectangleCellBase j) (toricBranchLineRectangleVerticalPoint j.succ (-6)) :=
  toricBranchLineRectangleHorizontal (-6) bottom_ne_zero (cuts j.castSucc) (cuts j.succ)

def toricBranchLineRectangleCellRight (j : Fin 4) :
    Path (toricBranchLineRectangleVerticalPoint j.succ (-6)) (toricBranchLineRectangleVerticalPoint j.succ 6) :=
  toricBranchLineRectangleVertical j.succ (-6) 6

def toricBranchLineRectangleCellTop (j : Fin 4) :
    Path (toricBranchLineRectangleVerticalPoint j.succ 6) (toricBranchLineRectangleVerticalPoint j.castSucc 6) :=
  (toricBranchLineRectangleHorizontal 6 top_ne_zero (cuts j.castSucc) (cuts j.succ)).symm

def toricBranchLineRectangleCellLeft (j : Fin 4) :
    Path (toricBranchLineRectangleVerticalPoint j.castSucc 6) (toricBranchLineRectangleCellBase j) :=
  (toricBranchLineRectangleVertical j.castSucc (-6) 6).symm

/-- The positive boundary of the rectangle containing the indicated puncture. -/
def toricBranchLineRectangleCellLoop (j : Fin 4) :
    Path (toricBranchLineRectangleCellBase j) (toricBranchLineRectangleCellBase j) :=
  (((toricBranchLineRectangleCellBottom j).trans (toricBranchLineRectangleCellRight j)).trans
    (toricBranchLineRectangleCellTop j)).trans (toricBranchLineRectangleCellLeft j)

def toricBranchLineMeridianBasepoint : X :=
  toricBranchLineRectangleHorizontalPoint (-6) bottom_ne_zero (-6)

def toricBranchLineMeridianReference (j : Fin 4) :
    Path toricBranchLineMeridianBasepoint (toricBranchLineRectangleCellBase j) :=
  toricBranchLineRectangleHorizontal (-6) bottom_ne_zero (-6) (cuts j.castSucc)

/-- A rectangular meridian carried to the common bottom-left basepoint. -/
def toricBranchLineMeridian (j : Fin 4) : Path toricBranchLineMeridianBasepoint toricBranchLineMeridianBasepoint :=
  ((toricBranchLineMeridianReference j).trans (toricBranchLineRectangleCellLoop j)).trans
    (toricBranchLineMeridianReference j).symm

/-- The restriction of an affine branch equation to the transverse slice. -/
def toricBranchLineBranchValue (b : Fin 4) : C(X, ℂ) :=
  ⟨fun z => z.val + toricBranchLineOffsets b, continuous_subtype_val.add continuous_const⟩

private theorem branchOffset_im (b : Fin 4) : (toricBranchLineOffsets b).im = 0 := by
  fin_cases b <;> norm_num [toricBranchLineOffsets]

private theorem branchPoint_re (b : Fin 4) : (-toricBranchLineOffsets b).re = -(toricBranchLineOffsets b).re :=
  Complex.neg_re _

private theorem branchRectangleCuts_le (j : Fin 4) : cuts j.castSucc ≤ cuts j.succ := by
  fin_cases j <;> norm_num [toricBranchLineRectangleCuts]

private theorem horizontal_coordinate_between (t : I) {x y : ℝ} (h : x ≤ y) :
    x ≤ x + (t : ℝ) * (y - x) ∧ x + (t : ℝ) * (y - x) ≤ y := by
  constructor
  · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h)]

theorem toricBranchLineRectangleCell_real_between (j : Fin 4) (t : I) :
    cuts j.castSucc ≤ ((toricBranchLineRectangleCellLoop j t).val).re ∧
      ((toricBranchLineRectangleCellLoop j t).val).re ≤ cuts j.succ := by
  let l := cuts j.castSucc
  let r := cuts j.succ
  have h : l ≤ r := branchRectangleCuts_le j
  have hBottom (s : I) : l ≤ ((toricBranchLineRectangleCellBottom j s).val).re ∧
      ((toricBranchLineRectangleCellBottom j s).val).re ≤ r := by
    change l ≤ (toricBranchLineRectPoint (l + (s : ℝ) * (r - l)) (-6)).re ∧
      (toricBranchLineRectPoint (l + (s : ℝ) * (r - l)) (-6)).re ≤ r
    simpa only [toricBranchLineRectPoint_re] using horizontal_coordinate_between s h
  have hTop (s : I) : l ≤ ((toricBranchLineRectangleCellTop j s).val).re ∧
      ((toricBranchLineRectangleCellTop j s).val).re ≤ r := by
    change l ≤ (toricBranchLineRectPoint (l + ((σ s : I) : ℝ) * (r - l)) 6).re ∧
      (toricBranchLineRectPoint (l + ((σ s : I) : ℝ) * (r - l)) 6).re ≤ r
    simpa only [toricBranchLineRectPoint_re] using horizontal_coordinate_between (σ s) h
  simp only [toricBranchLineRectangleCellLoop, Path.trans_apply]
  split_ifs
  · exact hBottom _
  · change l ≤ (toricBranchLineRectPoint r _).re ∧ (toricBranchLineRectPoint r _).re ≤ r
    simpa only [toricBranchLineRectPoint_re] using And.intro h le_rfl
  · exact hTop _
  · change l ≤ (toricBranchLineRectPoint l _).re ∧ (toricBranchLineRectPoint l _).re ≤ r
    simpa only [toricBranchLineRectPoint_re] using And.intro le_rfl h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rectangle contributes a full positive turn for its own puncture
and zero argument increment for each of the other three punctures. -/
theorem toricBranchLineRectangleCell_has_argumentLift (j b : Fin 4) :
    ∃ F : C(I, ℝ),
      (∀ t, Complex.exp ((F t : ℂ) * Complex.I) =
        toricBranchLineBranchValue b (toricBranchLineRectangleCellLoop j t) /
          (‖toricBranchLineBranchValue b (toricBranchLineRectangleCellLoop j t)‖ : ℂ)) ∧
      F 1 - F 0 = if b = Fin.rev j then 2 * Real.pi else 0 := by
  by_cases hb : b = Fin.rev j
  · rw [if_pos hb]
    obtain ⟨hL, hR⟩ := (toricBranchLineRectangle_cell_contains_branch_iff j b).mpr hb
    rw [branchPoint_re] at hL hR
    apply argument_lift_of_four_halfPlane_paths (toricBranchLineBranchValue b)
      (toricBranchLineRectangleCellBottom j) (toricBranchLineRectangleCellRight j)
      (toricBranchLineRectangleCellTop j) (toricBranchLineRectangleCellLeft j)
    · intro t
      change (toricBranchLineRectPoint _ (-6) + toricBranchLineOffsets b).im < 0
      rw [Complex.add_im, toricBranchLineRectPoint_im, branchOffset_im, add_zero]
      norm_num
    · intro t
      change 0 < (toricBranchLineRectPoint (cuts j.succ) _ + toricBranchLineOffsets b).re
      rw [Complex.add_re, toricBranchLineRectPoint_re]
      linarith
    · intro t
      change 0 < (toricBranchLineRectPoint _ 6 + toricBranchLineOffsets b).im
      rw [Complex.add_im, toricBranchLineRectPoint_im, branchOffset_im, add_zero]
      norm_num
    · intro t
      change (toricBranchLineRectPoint (cuts j.castSucc) _ + toricBranchLineOffsets b).re < 0
      rw [Complex.add_re, toricBranchLineRectPoint_re]
      linarith
  · rw [if_neg hb]
    apply argument_lift_of_verticalHalfPlane_loop
    have hOut : ¬ (cuts j.castSucc < (-toricBranchLineOffsets b).re ∧
        (-toricBranchLineOffsets b).re < cuts j.succ) :=
      fun h => hb ((toricBranchLineRectangle_cell_contains_branch_iff j b).mp h)
    by_cases hL : (-toricBranchLineOffsets b).re < cuts j.castSucc
    · left
      intro t
      have ht := (toricBranchLineRectangleCell_real_between j t).1
      change 0 < ((toricBranchLineRectangleCellLoop j t).val + toricBranchLineOffsets b).re
      rw [Complex.add_re]
      rw [branchPoint_re] at hL
      linarith
    · right
      intro t
      have hCut := toricBranchLineRectangleCuts_ne_branch j.castSucc b
      have hCut' := toricBranchLineRectangleCuts_ne_branch j.succ b
      have ht := (toricBranchLineRectangleCell_real_between j t).2
      have hR : cuts j.succ < (-toricBranchLineOffsets b).re := by
        apply lt_of_le_of_ne _ hCut'
        exact le_of_not_gt (fun h => hOut ⟨lt_of_le_of_ne (le_of_not_gt hL) hCut, h⟩)
      change ((toricBranchLineRectangleCellLoop j t).val + toricBranchLineOffsets b).re < 0
      rw [Complex.add_re]
      rw [branchPoint_re] at hR
      linarith

end

end Uniruledness.AbelianCover
