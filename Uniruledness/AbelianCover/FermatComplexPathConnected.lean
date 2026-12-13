import Uniruledness.AbelianCover.ComplexCubeRootSegment
import Uniruledness.AbelianCover.FermatProjectiveComplexCharts
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.LinearCombination

/-!
# Path connectedness of the actual Fermat complex points
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped unitInterval

noncomputable section

private def cubeRootScale (a : ℂ) (t : ℝ) : ℂ :=
  (↑(t ^ (1 / 3 : ℝ)) : ℂ) * a

private theorem cubeRootScale_continuous (a : ℂ) : Continuous (cubeRootScale a) :=
  (Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))).mul continuous_const

private theorem cubeRootScale_pow (a : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    cubeRootScale a t ^ 3 = (t : ℂ) * a ^ 3 := by
  rw [cubeRootScale, mul_pow, ← Complex.ofReal_pow, real_cubicRoot_pow t ht]

private theorem cubeRootScale_zero (a : ℂ) : cubeRootScale a 0 = 0 := by
  simp [cubeRootScale]

private theorem cubeRootScale_one (a : ℂ) : cubeRootScale a 1 = a := by
  simp [cubeRootScale]

private def affineBasePoint : affineFermatComplexCurve := ⟨(-1, 0), by norm_num⟩

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineFermat_path_to_base (p : affineFermatComplexCurve) :
    Nonempty (Path p affineBasePoint) := by
  obtain ⟨r, hrC, hr₀, hr⟩ := exists_continuousCubeRoot_segment p.val.2 (-1)
  have hEnd : r 1 ^ 3 = -1 := by simpa using hr 1
  let q : affineFermatComplexCurve := ⟨(0, r 1), by simpa using hEnd⟩
  let f (t : I) : ℂ × ℂ := (cubeRootScale p.val.1 (1 - (t : ℝ)), r t)
  have hf (t : I) : (f t).1 ^ 3 + (f t).2 ^ 3 = -1 := by
    change cubeRootScale p.val.1 (1 - (t : ℝ)) ^ 3 + r t ^ 3 = _
    rw [cubeRootScale_pow _ _ (sub_nonneg.mpr t.property.2), hr t]
    push_cast
    linear_combination (1 - ((t : ℝ) : ℂ)) * p.property
  let γ : Path p q :=
    { toFun := fun t => ⟨f t, hf t⟩
      continuous_toFun := (((cubeRootScale_continuous p.val.1).comp
        (continuous_const.sub continuous_subtype_val)).prodMk hrC).subtype_mk hf
      source' := Subtype.ext (Prod.ext (by simp [f, cubeRootScale_one]) hr₀)
      target' := Subtype.ext (Prod.ext (by simp [f, q, cubeRootScale_zero]) rfl) }
  let g (t : I) : ℂ × ℂ := (cubeRootScale (-1) t, cubeRootScale (r 1) (1 - (t : ℝ)))
  have hg (t : I) : (g t).1 ^ 3 + (g t).2 ^ 3 = -1 := by
    change cubeRootScale (-1) t ^ 3 + cubeRootScale (r 1) (1 - (t : ℝ)) ^ 3 = _
    rw [cubeRootScale_pow _ _ t.property.1, cubeRootScale_pow _ _ (sub_nonneg.mpr t.property.2), hEnd]
    push_cast
    ring
  let δ : Path q affineBasePoint :=
    { toFun := fun t => ⟨g t, hg t⟩
      continuous_toFun := (((cubeRootScale_continuous (-1)).comp continuous_subtype_val).prodMk
        ((cubeRootScale_continuous (r 1)).comp (continuous_const.sub continuous_subtype_val))).subtype_mk hg
      source' := Subtype.ext (Prod.ext (by simp [g, q, cubeRootScale_zero]) (by simp [g, q, cubeRootScale_one]))
      target' := Subtype.ext (Prod.ext (by simp [g, affineBasePoint, cubeRootScale_one])
        (by simp [g, affineBasePoint, cubeRootScale_zero])) }
  exact ⟨γ.trans δ⟩

/-- The complex affine Fermat curve is path connected. -/
theorem affineFermatComplexCurve_pathConnectedSpace : PathConnectedSpace affineFermatComplexCurve := by
  refine ⟨⟨affineBasePoint⟩, fun p q => ?_⟩
  obtain ⟨γ⟩ := affineFermat_path_to_base p
  obtain ⟨δ⟩ := affineFermat_path_to_base q
  exact ⟨γ.trans δ.symm⟩

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex projective Fermat cubic is path connected, and hence
its finite powers are connected. -/
theorem fermatProjectiveComplexCurve_pathConnectedSpace : PathConnectedSpace fermatProjectiveComplexCurve := by
  let r : ℂ := -(↑((2 : ℝ) ^ (1 / 3 : ℝ)) : ℂ)
  have hr : r ^ 3 = -2 := by
    change (-(↑((2 : ℝ) ^ (1 / 3 : ℝ)) : ℂ)) ^ 3 = -2
    rw [neg_pow, ← Complex.ofReal_pow, real_cubicRoot_pow 2 (by norm_num)]
    norm_num
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  let a : affineFermatComplexCurve := ⟨(1, r), by change 1 ^ 3 + r ^ 3 = -1; rw [hr]; norm_num⟩
  let b : fermatProjectiveComplexCurve := fermatProjectiveCyclicChart 0 a
  have hCommon (i : Fin 3) : ∃ p : affineFermatComplexCurve, fermatProjectiveCyclicChart i p = b := by
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hCases with rfl | rfl | rfl
    · exact ⟨a, rfl⟩
    · have hQ : r ^ 3 + (1 : ℂ) ^ 3 = -1 := by rw [hr]; norm_num
      refine ⟨⟨(r, 1), hQ⟩, Subtype.ext ?_⟩
      have h := fermatCyclicProjectiveMap_change_first 0 (1, r) (one_ne_zero : (1 : ℂ) ≠ 0)
      simpa only [fermatProjectiveCyclicChart, b, a, zero_add, div_one, inv_one] using h
    · have hQ : r⁻¹ ^ 3 + r⁻¹ ^ 3 = -1 := by simp only [inv_pow, hr]; norm_num
      refine ⟨⟨(r⁻¹, r⁻¹), hQ⟩, Subtype.ext ?_⟩
      have h := fermatCyclicProjectiveMap_change_second 0 (1, r) hr₀
      simpa only [fermatProjectiveCyclicChart, b, a, zero_add, one_div] using h
  have hPath (q : fermatProjectiveComplexCurve) : Nonempty (Path q b) := by
    obtain ⟨i, p, hp, _⟩ := fermatProjectiveComplexCurve_has_cyclicGraphPoint q
    obtain ⟨a', ha'⟩ := hCommon i
    obtain ⟨γ⟩ := affineFermat_path_to_base p
    obtain ⟨δ⟩ := affineFermat_path_to_base a'
    let τ := (γ.trans δ.symm).map (fermatProjectiveCyclicChart_isOpenEmbedding i).continuous
    exact ⟨τ.cast hp.symm ha'.symm⟩
  refine ⟨⟨b⟩, fun p q => ?_⟩
  obtain ⟨γ⟩ := hPath p
  obtain ⟨δ⟩ := hPath q
  exact ⟨γ.trans δ.symm⟩

end

end Uniruledness.AbelianCover
