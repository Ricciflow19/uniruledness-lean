import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Uniruledness.AbelianCover.NormalizationGlobalMeridianMonodromy
import Uniruledness.AbelianCover.NormalizationTransverseBranchDisk
import Uniruledness.AbelianCover.ToricBranchLineRectangle
import Uniruledness.AbelianCover.TransverseCubicDiskArcs

/-!
# Contraction of an actual lifted triple meridian in the normalization
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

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
      s < 1 / 8 ∧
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
  have hEighth : s < 1 / 8 := by
    have h := pow_le_pow_left₀ hδ.le (min_le_right (r / 2) (1 / 4 : ℝ)) 3
    exact h.trans_lt (by norm_num)
  have hSmall : s < 1 := hEighth.trans (by norm_num)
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
  refine ⟨s, hs, hSmall, hEighth, x, hX, L, ?_, ?_⟩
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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed lift that contracts in the normalization can be moved to
any sheet above the same basepoint using a deck transformation. -/
theorem normalizationUnramified_contractible_closed_lift_from_any_sheet
    {y : X} (γ : Path y y) {x u : Y} (hx : π x = y) (hu : π u = y)
    (L : Path x x) (hProj : (L.map cov.continuous).cast hx.symm hx.symm = γ)
    (hNull : (L.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).Homotopic
      (Path.refl x.val)) :
    ∃ Q : Path u u, (Q.map cov.continuous).cast hu.symm hu.symm = γ ∧
      (Q.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).Homotopic
        (Path.refl u.val) := by
  obtain ⟨g, hg⟩ := normalizationUnramifiedComplexProjection_isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
    (hu.trans hx.symm)
  let Q : Path u u := (L.map (continuous_const_smul g)).cast hg.symm hg.symm
  refine ⟨Q, ?_, ?_⟩
  · apply DFunLike.ext
    intro t
    change π (g • L t) = γ t
    have h : π (g • L t) = π (L t) := Subtype.ext (normalizationComplexDeck_proj g (L t).val)
    exact h.trans (DFunLike.congr_fun hProj t)
  · let f : C(normalizationComplexPoints, normalizationComplexPoints) := ⟨fun v => g • v, continuous_const_smul g⟩
    have hU : u.val = f x.val := congrArg (Subtype.val : Y → normalizationComplexPoints) hg.symm
    have h := (hNull.map f).pathCast hU hU
    have hQ : Q.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints)) =
        ((L.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).map
          f.continuous).cast hU hU := DFunLike.ext _ _ (fun _ => rfl)
    have hR : ((Path.refl x.val).map f.continuous).cast hU hU = Path.refl u.val :=
      DFunLike.ext _ _ (fun _ => hU.symm)
    rwa [← hQ, hR] at h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A contractible closed lift in the normalization remains contractible
when its projected loop is transported to another basepoint. -/
theorem normalizationUnramified_contractible_lift_along_reference
    {o y : X} (r : Path o y) (γ : Path y y) {x u : Y} (hx : π x = y) (hu : π u = o)
    (L : Path x x) (hProj : (L.map cov.continuous).cast hx.symm hx.symm = γ)
    (hNull : (L.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).Homotopic
      (Path.refl x.val)) :
    ∃ P : Path u u, (P.map cov.continuous).cast hu.symm hu.symm = (r.trans γ).trans r.symm ∧
      (P.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).Homotopic
        (Path.refl u.val) := by
  let R := normalizationUnramifiedLiftPath r u hu
  let v := R 1
  have hv : π v = y := (normalizationUnramifiedLiftPath_project r u hu 1).trans r.target
  obtain ⟨Q, hQ, hQNull⟩ :=
    normalizationUnramified_contractible_closed_lift_from_any_sheet γ hx hv L hProj hNull
  let P := (R.trans Q).trans R.symm
  refine ⟨P, ?_, ?_⟩
  · apply DFunLike.ext
    intro t
    change π (P t) = ((r.trans γ).trans r.symm) t
    simp only [P, Path.trans_apply]
    split_ifs
    · exact normalizationUnramifiedLiftPath_project r u hu _
    · exact DFunLike.congr_fun hQ _
    · exact normalizationUnramifiedLiftPath_project r u hu (σ _)
  · let R' := R.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))
    have h := ((Path.Homotopic.refl R').hcomp hQNull).hcomp (Path.Homotopic.refl R'.symm)
    have hRefl : ((R'.trans (Path.refl v.val)).trans R'.symm).Homotopic (Path.refl u.val) := by
      apply Path.Homotopic.Quotient.eq.mp
      simp only [mk_trans, mk_refl, mk_symm, trans_refl, trans_symm]
    simpa only [P, R', Path.map_trans, Path.map_symm] using h.trans hRefl

end

end Uniruledness.AbelianCover
