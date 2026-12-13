import Uniruledness.AbelianCover.NegativeHAnalyticFrameLaurent
import Uniruledness.AbelianCover.ToricAnalyticFrameCech
import Uniruledness.AbelianCover.BranchCharacterGlobalSections

/-!
# Vanishing of analytic global sections of negative toric twists
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

theorem toricCechPuncturedCoordinates_singleton (i : MaximalChart) :
    toricCechPuncturedCoordinates i {i} = ∅ := by
  ext j
  have hj : chartFacet i j ∈ chartFacets i := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  simp [toricCechPuncturedCoordinates, hj]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10500000 in
/-- The negative twist has no nonzero holomorphic compatible family on the toric vertices. -/
theorem negativeH_analyticCechZero_eq_zero_on_vertices (k : ℤ) (hk : 0 < k)
    (f : MaximalChart → V → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hGlue : ∀ i j, EqOn (toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i (f i))
      (toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) j (f j)) torus) :
    ∀ i, f i = 0 := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let F := fun i => toricAnalyticNormalizeFrame (E := ℂ) d i (f i)
  have hF (i : MaximalChart) : DifferentiableOn ℂ (F i) torus :=
    toricAnalyticNormalizeFrame_differentiableOn _ _ (hf i).differentiableOn
  have hSupp (i : MaximalChart) (m : Ray) (hm : toricLaurentCoefficient (F i)
      (toricLaurentChartExponentEquiv 0 m) ≠ 0) : ∀ a, 0 ≤ rayPairing a (toricLaurentExponent m) + d a := by
    intro a
    obtain ⟨j, hj⟩ := exists_maximalChart_ray a
    have hC := toricLaurentCoefficient_congr_torus (hGlue i j) (toricLaurentChartExponentEquiv 0 m)
    have hm' : toricLaurentCoefficient (F j) (toricLaurentChartExponentEquiv 0 m) ≠ 0 :=
      fun hz => hm (hC.trans hz)
    exact toricLaurent_normalizeFrame_support d {j} (i := j) (by simp)
      (hf j).differentiableOn m hm' a (by simpa [mem_cechCommonRays] using hj)
  have hD (a : Fin 6) : d a ≤ 0 := by
    fin_cases a <;> simp [d, liftCoordinates, hk.le]
  have hC (i : MaximalChart) (m : Ray) : toricLaurentCoefficient (F i) m = 0 := by
    let n := (toricLaurentChartExponentEquiv 0).symm m
    have hm : toricLaurentChartExponentEquiv 0 n = m := Equiv.apply_symm_apply _ _
    rw [← hm]
    by_contra hn
    have h := hSupp i n hn
    have hZero : toricLaurentExponent n = 0 := character_eq_zero_of_nonnegative_rayPairings _ (by
      intro a
      have ha := h a
      have hd := hD a
      omega)
    simpa [hZero, d, liftCoordinates, not_le.mpr hk] using h 5
  intro i
  have hEq : EqOn (F i) (toricAnalyticNormalizeFrame (E := ℂ) d i 0) torus := by
    intro z hz
    rw [← (toricLaurentExpansion_hasSum (hF i) hz).tsum_eq]
    simp [toricAnalyticNormalizeFrame, hC]
  have hLoc := toricAnalyticFrame_eqOn_of_normalize_eq d i {i}
    (hf i).differentiableOn (differentiable_const (c := (0 : ℂ))).differentiableOn hEq
  funext x
  apply hLoc
  simp [toricCechPuncturedCoordinates_singleton, puncturedCoordinates]

end

end Uniruledness.AbelianCover
