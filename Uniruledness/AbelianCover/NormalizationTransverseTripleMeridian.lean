import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Uniruledness.AbelianCover.NormalizationComplexDeckCovering
import Uniruledness.AbelianCover.NormalizationTransverseBranchDisk
import Uniruledness.AbelianCover.ToricBranchLineRectangle
import Uniruledness.AbelianCover.TransverseCubicDiskArcs

/-!
# Contraction of an actual lifted triple meridian in the normalization
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

private abbrev X := ToricUnramifiedComplexPoints
private abbrev Y := NormalizationUnramifiedComplexPoints
private abbrev π := normalizationUnramifiedComplexProjection
private abbrev cov := normalizationUnramifiedComplexProjection_isCoveringMap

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
      exact (not_le_of_gt hSmall) ((transverseBranchLineOffsets_real_gap b k hk.symm).trans hAbs)⟩

def toricBranchLineSmallCircle (b : Fin 4) (s : ℝ) (hs : 0 < s) (hSmall : s < 1) :
    Path (toricBranchLineSmallCirclePoint b s hs hSmall 0) (toricBranchLineSmallCirclePoint b s hs hSmall 0) where
  toFun := toricBranchLineSmallCirclePoint b s hs hSmall
  continuous_toFun := (continuous_const.add (transverseCubicDiskCircle_continuous s)).subtype_mk _
  source' := rfl
  target' := Subtype.ext (by
    change -toricBranchLineOffsets b + transverseCubicDiskCircle s 1 =
      -toricBranchLineOffsets b + transverseCubicDiskCircle s 0
    rw [transverseCubicDiskCircle_end])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 43000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A small positive meridian in the actual transverse line has a closed
lift after three turns, and that lift contracts in the normalization. -/
theorem normalizationTransverseTripleMeridian_has_contractible_lift (b : Fin 4) :
    ∃ (s : ℝ) (hs : 0 < s) (hSmall : s < 1),
      ∃ (x : Y) (hX : π x = toricBranchLinePuncturedMap (toricBranchLineSmallCirclePoint b s hs hSmall 0))
        (L : Path x x),
      let γ := (toricBranchLineSmallCircle b s hs hSmall).map toricBranchLinePuncturedMap.continuous
      (L.map cov.continuous).cast hX.symm hX.symm = (γ.trans γ).trans γ ∧
        (L.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).Homotopic
          (Path.refl x.val) := by
  obtain ⟨r, hr, F, hF⟩ := normalizationTransverseBranchDisk_exists b
  let δ := min (r / 2) (1 / 4 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  let s := δ ^ 3
  have hs : 0 < s := pow_pos hδ _
  have hSmall : s < 1 := by
    have h := pow_le_pow_left₀ hδ.le (min_le_right (r / 2) (1 / 4 : ℝ)) 3
    exact h.trans_lt (by norm_num)
  let B := Metric.ball (0 : ℂ) r
  let d (j : ℕ) (t : I) : B :=
    ⟨transverseCubicDiskArc δ j t, by
      rw [Metric.mem_ball, dist_zero_right, transverseCubicDiskArc_norm δ hδ.le]
      exact hδr⟩
  have hEnd (j : ℕ) : d j 1 = d (j + 1) 0 := Subtype.ext (transverseCubicDiskArc_end δ j)
  have hClose : d 3 0 = d 0 0 := Subtype.ext (transverseCubicDiskArc_three δ)
  let arc (j : ℕ) : Path (d j 0) (d (j + 1) 0) :=
    { toFun := d j
      continuous_toFun := (transverseCubicDiskArc_continuous δ j).subtype_mk _
      source' := rfl
      target' := hEnd j }
  let γ := (toricBranchLineSmallCircle b s hs hSmall).map toricBranchLinePuncturedMap.continuous
  have hProjection (j : ℕ) (t : I) : normalizationComplexProjection (F (d j t)) = (γ t).val := by
    rw [hF]
    change toricComplexVertexMap 2 ![0, 1, -toricBranchLineOffsets b + transverseCubicDiskArc δ j t ^ 3] =
      toricComplexVertexMap 2 ![0, 1, -toricBranchLineOffsets b + transverseCubicDiskCircle s t]
    rw [transverseCubicDiskArc_cube]
  let u (j : ℕ) (t : I) : Y := ⟨F (d j t), (hProjection j t).symm ▸ (γ t).property⟩
  let lift (j : ℕ) : Path (u j 0) (u (j + 1) 0) :=
    { toFun := u j
      continuous_toFun := (F.continuous.comp (arc j).continuous).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg F (hEnd j)) }
  let x := u 0 0
  have hX : π x = toricBranchLinePuncturedMap (toricBranchLineSmallCirclePoint b s hs hSmall 0) :=
    Subtype.ext (hProjection 0 0)
  have hEnds : u 0 0 = u 3 0 := Subtype.ext (congrArg F hClose.symm)
  let L : Path x x := ((lift 0).trans (lift 1)).trans ((lift 2).cast rfl hEnds)
  refine ⟨s, hs, hSmall, x, hX, L, ?_, ?_⟩
  · apply DFunLike.ext
    intro t
    change π (L t) = ((γ.trans γ).trans γ) t
    simp only [L, Path.trans_apply, Path.cast_coe]
    split_ifs
    · exact Subtype.ext (hProjection 0 _)
    · exact Subtype.ext (hProjection 1 _)
    · exact Subtype.ext (hProjection 2 _)
  · let K : Path (d 0 0) (d 0 0) := ((arc 0).trans (arc 1)).trans ((arc 2).cast rfl hClose.symm)
    have hK : L.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints)) =
        K.map F.continuous := by
      apply DFunLike.ext
      intro t
      change (L t).val = F (K t)
      simp only [L, K, Path.trans_apply, Path.cast_coe]
      split_ifs <;> rfl
    letI : ContractibleSpace B := (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, Metric.mem_ball_self hr⟩
    rw [hK]
    exact (SimplyConnectedSpace.paths_homotopic K (Path.refl (d 0 0))).map F

end

end Uniruledness.AbelianCover
