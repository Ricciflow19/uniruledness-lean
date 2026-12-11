import Uniruledness.AbelianCover.NormalizationComplexCubicTopology
import Uniruledness.AppendixA.ComplexProjectiveDiagonal

/-!
# The diagonal deck action on ordinary complex points
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA

noncomputable section

/-- The three independent multipliers of the homogeneous branch radicals. -/
abbrev NormalizationComplexDeckGroup := Fin 3 → rootsOfUnity 3 ℂ

private def homogeneousMultiplier (g : NormalizationComplexDeckGroup) : Fin 4 → ℂˣ :=
  Fin.lastCases 1 fun j => (g j).val

private theorem homogeneousMultiplier_one : homogeneousMultiplier 1 = 1 := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [homogeneousMultiplier]

private theorem homogeneousMultiplier_mul (g h : NormalizationComplexDeckGroup) :
    homogeneousMultiplier (g * h) = homogeneousMultiplier g * homogeneousMultiplier h := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [homogeneousMultiplier]

private theorem homogeneousMultiplier_cube (g : NormalizationComplexDeckGroup) (j : Fin 4) :
    (homogeneousMultiplier g j : ℂ) ^ 3 = 1 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [homogeneousMultiplier]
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

end

end Uniruledness.AbelianCover
