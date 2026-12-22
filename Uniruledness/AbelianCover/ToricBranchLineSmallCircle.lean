import Uniruledness.AbelianCover.ToricBranchLineRectangle
import Uniruledness.AbelianCover.TransverseCubicDiskArcs

/-!
# The positive meridian of a puncture in the transverse line
-/

namespace Uniruledness.AbelianCover

open unitInterval

noncomputable section

private theorem transverseBranchLineOffsets_real_gap (i k : Fin 4) (hik : i ≠ k) :
    1 ≤ |(toricBranchLineOffsets i).re - (toricBranchLineOffsets k).re| := by
  fin_cases i <;> fin_cases k <;> norm_num at hik <;> norm_num [toricBranchLineOffsets]

/-- The positive circle around a branch point, with radius in `(0,1)`,
lies in the actual transverse complement. -/
def toricBranchLineSmallCirclePoint (b : Fin 4) (s : ℝ) (hs : 0 < s) (hSmall : s < 1) (t : I) :
    toricBranchLinePunctured :=
  ⟨-toricBranchLineOffsets b + transverseCubicDiskCircle s t, fun k h => by
    have hC : transverseCubicDiskCircle s t = toricBranchLineOffsets b - toricBranchLineOffsets k := by
      linear_combination h
    have hN := transverseCubicDiskCircle_norm s hs.le t
    by_cases hk : k = b
    · subst k
      rw [hC, sub_self, norm_zero] at hN
      exact hs.ne' hN.symm
    · have hAbs : |(toricBranchLineOffsets b).re - (toricBranchLineOffsets k).re| ≤ s := by
        have hBound := Complex.abs_re_le_norm (transverseCubicDiskCircle s t)
        rw [hN, hC, Complex.sub_re] at hBound
        exact hBound
      exact (not_le_of_gt hSmall) ((transverseBranchLineOffsets_real_gap b k (fun h => hk h.symm)).trans hAbs)⟩

def toricBranchLineSmallCircle (b : Fin 4) (s : ℝ) (hs : 0 < s) (hSmall : s < 1) :
    Path (toricBranchLineSmallCirclePoint b s hs hSmall 0) (toricBranchLineSmallCirclePoint b s hs hSmall 0) where
  toFun := toricBranchLineSmallCirclePoint b s hs hSmall
  continuous_toFun := (continuous_const.add (transverseCubicDiskCircle_continuous s)).subtype_mk _
  source' := rfl
  target' := Subtype.ext (by
    change -toricBranchLineOffsets b + transverseCubicDiskCircle s 1 =
      -toricBranchLineOffsets b + transverseCubicDiskCircle s 0
    rw [transverseCubicDiskCircle_end])

end

end Uniruledness.AbelianCover
