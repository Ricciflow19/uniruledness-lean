import Uniruledness.AbelianCover.ToricBranchLineMeridianGeneration
import Uniruledness.AbelianCover.ToricBranchMovingMeridianWinding
import Uniruledness.AbelianCover.ToricBranchTransverseMovingMeridians

/-!
# Comparing the rectangular and circular meridians in the transverse fiber
-/

namespace Uniruledness.AbelianCover

open unitInterval Path.Homotopic.Quotient

noncomputable section

private abbrev X := toricBranchLinePunctured
private abbrev a := toricBranchLineMeridianBasepoint
private abbrev b := toricBranchTransverseMovingBasepoint

private theorem originalBasepoint_below : a.val.im < 0 := by
  change (toricBranchLineRectPoint (-6) (-6)).im < 0
  rw [toricBranchLineRectPoint_im]
  norm_num

private theorem movingBasepoint_below : b.val.im < 0 := by
  change (-Complex.I).im < 0
  simp

/-- A common path from the rectangle basepoint to the moving-circle
basepoint, below all four punctures. -/
def toricBranchTransverseChangeBasepoint : Path a b :=
  toricBranchLineLowerStraightPath originalBasepoint_below movingBasepoint_below

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem transverseMovingCircle_winding_one (i : Fin 4)
    (o : toricBranchLineMeridianOpen (Fin.rev i))
    (C : Path o o) (hC : ∀ t, (C t).val = toricBranchTransverseMovingCircle i t) :
    (toricBranchLineMeridianRegionWinding (Fin.rev i) o (FundamentalGroup.fromPath (mk C))).toAdd = 1 := by
  let p := toricBranchTransverseMovingParameters i
  let q := C.map (toricBranchLineMeridianDirection (Fin.rev i)).continuous
  obtain ⟨F, hf, hInc⟩ := toricBranchMovingMeridianCircle_argument_lift i i p
  have hLift (t : I) : Complex.exp ((F t : ℂ) * Complex.I) = (q t).val := by
    change _ = (toricBranchLineMeridianDirection (Fin.rev i) (C t)).val
    rw [toricBranchLineMeridianDirection_val, Fin.rev_rev, hC]
    have hZ : toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (p, t)) =
        (toricBranchTransverseMovingCircle i t).val + toricBranchLineOffsets i := by
      change (toricBranchTransverseMovingCircle i t).val - (toricBranchArrangementRealPuncture i 0 : ℂ) = _
      rw [toricBranchArrangementRealPuncture_transverse, sub_neg_eq_add]
    simpa only [hZ] using hf t
  have h := unitCircleWinding_eq_of_angle_lift q F hLift
  rw [if_pos rfl] at hInc
  rw [hInc, div_self (by positivity)] at h
  exact_mod_cast h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rectangular meridian of a branch is a power of its circular
moving meridian, after their basepoints are identified below the punctures. -/
theorem toricBranchTransverseRectangleMeridian_is_zpow_moving (i : Fin 4) :
    ∃ n : ℤ, toricBranchLineMeridianClass (Fin.rev i) =
      (FundamentalGroup.fromPath (mk ((toricBranchTransverseChangeBasepoint.trans
        (toricBranchTransverseMovingMeridian i)).trans toricBranchTransverseChangeBasepoint.symm))) ^ n := by
  let j := Fin.rev i
  let W := toricBranchTransverseChangeBasepoint.trans (toricBranchTransverseMovingReference i)
  have hW (t : I) : W t ∈ toricBranchLineMeridianOpen j := by
    left
    change (W t).val.im < 0
    simp only [W, Path.trans_apply]
    split_ifs
    · exact toricBranchLineLowerStraightPath_below originalBasepoint_below movingBasepoint_below _
    · exact toricBranchTransverseMovingReference_below i _
  let old := toricBranchLineMeridianRegionBasepoint j
  let center : toricBranchLineMeridianOpen j :=
    ⟨toricBranchTransverseMovingCircleBase i, W.target ▸ hW 1⟩
  let S := toricBranchLinePathInMeridianRegion (j := j) (a := old) (b := center) W hW
  let C := toricBranchLinePathInMeridianRegion (j := j) (a := center) (b := center)
    (toricBranchTransverseMovingCircle i) (toricBranchTransverseMovingCircle_in_region i)
  have hCircle := transverseMovingCircle_winding_one i center C (fun _ => rfl)
  obtain ⟨n, hn⟩ := toricBranchLineMeridianClass_eq_zpow_of_local_winding_one j C S hCircle
  have hMap : ((S.trans C).trans S.symm).map
        (continuous_subtype_val : Continuous (Subtype.val : toricBranchLineMeridianOpen j → X)) =
      (W.trans (toricBranchTransverseMovingCircle i)).trans W.symm := by
    apply DFunLike.ext
    intro t
    change (((S.trans C).trans S.symm) t).val = ((W.trans (toricBranchTransverseMovingCircle i)).trans W.symm) t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  rw [hMap] at hn
  refine ⟨n, hn.trans (congrArg (fun x => x ^ n) ?_)⟩
  apply congrArg FundamentalGroup.fromPath
  simp only [W, toricBranchTransverseMovingMeridian, mk_trans, mk_symm, pathQuotient_symm_of_trans, trans_assoc]

end

end Uniruledness.AbelianCover
