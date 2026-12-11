import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering
import Uniruledness.AppendixA.ComplexProjectiveDiagonal

/-!
# The diagonal deck action on ordinary complex points
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA

noncomputable section

/-- The three independent multipliers of the homogeneous branch radicals. -/
abbrev NormalizationComplexDeckGroup := Fin 3 → rootsOfUnity 3 ℂ

/-- Homogeneous deck multipliers, normalized to one in the fourth coordinate. -/
def homogeneousMultiplier (g : NormalizationComplexDeckGroup) : Fin 4 → ℂˣ :=
  Fin.lastCases 1 fun j => (g j).val

private theorem homogeneousMultiplier_last (g : NormalizationComplexDeckGroup) :
    homogeneousMultiplier g (Fin.last 3) = 1 := by
  simp only [homogeneousMultiplier, Fin.lastCases_last]

private theorem homogeneousMultiplier_one : homogeneousMultiplier 1 = 1 := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact homogeneousMultiplier_last 1
  · simp [homogeneousMultiplier]

private theorem homogeneousMultiplier_mul (g h : NormalizationComplexDeckGroup) :
    homogeneousMultiplier (g * h) = homogeneousMultiplier g * homogeneousMultiplier h := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Pi.mul_apply, homogeneousMultiplier_last, one_mul]
  · simp [homogeneousMultiplier]

private theorem homogeneousMultiplier_cube (g : NormalizationComplexDeckGroup) (j : Fin 4) :
    (homogeneousMultiplier g j : ℂ) ^ 3 = 1 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [homogeneousMultiplier_last, Units.val_one, one_pow]
  · simpa only [homogeneousMultiplier, Fin.lastCases_castSucc] using
      (mem_rootsOfUnity' 3 (g k).val).mp (g k).property

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationComplex_diagonal_mem (g : NormalizationComplexDeckGroup)
    (q : normalizationComplexPoints) :
    (q.val.1, complexProjectiveDiagonal (homogeneousMultiplier g) q.val.2) ∈ normalizationComplexPoints := by
  obtain ⟨i, C, a, E, t, _, _, rfl, hBase, hRad, ha⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
  let w := homogeneousMultiplier g
  let u (j : Fin 3) := ((w (C.perm j.castSucc) : ℂ) / (w (C.perm 3) : ℂ)) * t.val.2 j
  have hPow (j : Fin 3) : u j ^ 3 = t.val.2 j ^ 3 := by
    dsimp only [u, w]
    rw [mul_pow, div_pow, homogeneousMultiplier_cube, homogeneousMultiplier_cube, div_one, one_mul]
  let T : C.complexPolynomialSolutions :=
    ⟨(t.val.1, u), t.property.1, t.property.2.1, fun j => (hPow j).trans (t.property.2.2 j)⟩
  have h : (E t).val.1 = (a t.val.1).val := congrArg Subtype.val (hBase t)
  rw [h, hRad t, branchComplexProjectiveChart_diagonal]
  exact C.complexPolynomialSolution_projectivePair_mem a ha T

/-- Apply the diagonal multipliers to the radical part of the projective product. -/
def normalizationComplexDeck (g : NormalizationComplexDeckGroup) (q : normalizationComplexPoints) :
    normalizationComplexPoints :=
  ⟨(q.val.1, complexProjectiveDiagonal (homogeneousMultiplier g) q.val.2), normalizationComplex_diagonal_mem g q⟩

instance normalizationComplexDeckMulAction : MulAction NormalizationComplexDeckGroup normalizationComplexPoints where
  smul := normalizationComplexDeck
  one_smul q := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change complexProjectiveDiagonal (homogeneousMultiplier 1) q.val.2 = q.val.2
    rw [homogeneousMultiplier_one, complexProjectiveDiagonal_one, id_eq]
  mul_smul g h q := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change complexProjectiveDiagonal (homogeneousMultiplier (g * h)) q.val.2 =
      complexProjectiveDiagonal (homogeneousMultiplier g) (complexProjectiveDiagonal (homogeneousMultiplier h) q.val.2)
    simp only [homogeneousMultiplier_mul, complexProjectiveDiagonal_mul, Function.comp_apply]

theorem normalizationComplexDeck_proj (g : NormalizationComplexDeckGroup) (q : normalizationComplexPoints) :
    normalizationComplexProjection (g • q) = normalizationComplexProjection q :=
  Subtype.ext rfl

instance normalizationComplexDeckContinuousConstSMul :
    ContinuousConstSMul NormalizationComplexDeckGroup normalizationComplexPoints where
  continuous_const_smul g :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((complexProjectiveDiagonal_continuous (homogeneousMultiplier g)).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
/-- In a normalized radical chart the stabilizer fixes the ratios
corresponding to the nonzero roots. -/
theorem normalizationComplexDeck_smul_eq_self_iff (g : NormalizationComplexDeckGroup)
    (q : normalizationComplexPoints) (π : Equiv.Perm (Fin 4)) (u : Fin 3 → ℂ)
    (hq : q.val.2 = branchComplexProjectiveChart π u) :
    g • q = q ↔ ∀ j, u j ≠ 0 → homogeneousMultiplier g (π j.castSucc) = homogeneousMultiplier g (π 3) := by
  let w := homogeneousMultiplier g
  constructor
  · intro h j hj
    have hRight := congrArg (fun p : normalizationComplexPoints => p.val.2) h
    change complexProjectiveDiagonal w q.val.2 = q.val.2 at hRight
    rw [hq, branchComplexProjectiveChart_diagonal] at hRight
    have hEq := (branchComplexProjectiveChart_isOpenEmbedding π).injective hRight
    have hRatio : (w (π j.castSucc) : ℂ) / (w (π 3) : ℂ) = 1 := by
      apply mul_right_cancel₀ hj
      simpa only [one_mul] using congrFun hEq j
    apply Units.ext
    simpa only [one_mul] using (div_eq_iff (w (π 3)).ne_zero).mp hRatio
  · intro h
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change complexProjectiveDiagonal w q.val.2 = q.val.2
    rw [hq, branchComplexProjectiveChart_diagonal]
    apply congrArg (branchComplexProjectiveChart π)
    funext j
    by_cases hj : u j = 0
    · simp only [hj, mul_zero]
    · change (w (π j.castSucc) : ℂ) / (w (π 3) : ℂ) * u j = u j
      have hW : w (π j.castSucc) = w (π 3) := h j hj
      rw [hW, div_self (w (π 3)).ne_zero, one_mul]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- No nonidentity deck element fixes a point over the branch complement. -/
theorem normalizationComplexDeck_eq_one_of_smul_eq_self (g : NormalizationComplexDeckGroup)
    (q : normalizationComplexPoints) (hq : normalizationComplexProjection q ∈ toricComplexBranchComplement)
    (hg : g • q = q) : g = 1 := by
  obtain ⟨i, C, a, E, t, _, _, rfl, hBase, hRad, hA⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
  rw [hBase] at hq
  have hNonzero := (C.complexPolynomialSolution_avoids_branches_iff t).mp
    ((toricComplexBranchComplement_chart i a hA t.val.1).mp hq)
  let w := homogeneousMultiplier g
  have hMultipliers (j : Fin 3) : w (C.perm j.castSucc) = w (C.perm 3) := by
    exact (normalizationComplexDeck_smul_eq_self_iff g (E t) C.perm t.val.2 (hRad t)).mp hg j (hNonzero j)
  have hAll (b : Fin 4) : w b = w (C.perm 3) := by
    by_cases hb : C.perm.symm b = Fin.last 3
    · exact congrArg w ((C.perm.apply_symm_apply b).symm.trans (congrArg C.perm hb))
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hb
      have h := (congrArg C.perm hj).trans (C.perm.apply_symm_apply b)
      exact (congrArg w h).symm.trans (hMultipliers j)
  have hLast : w 3 = 1 := by
    exact homogeneousMultiplier_last g
  have hOne : w (C.perm 3) = 1 := (hAll 3).symm.trans hLast
  funext j
  apply Subtype.ext
  change (g j).val = 1
  simpa only [w, homogeneousMultiplier, Fin.lastCases_castSucc] using (hAll j.castSucc).trans hOne

end

end Uniruledness.AbelianCover
