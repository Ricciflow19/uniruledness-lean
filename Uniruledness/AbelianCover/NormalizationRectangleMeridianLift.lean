import Uniruledness.AbelianCover.NormalizationComplexAffineLiftAngles
import Uniruledness.AbelianCover.NormalizationComplexBranchInertia
import Uniruledness.AbelianCover.NormalizationComplexDeckCovering
import Uniruledness.AbelianCover.ToricBranchLineRectangleWinding

/-!
# Radical phases after lifting a rectangular meridian
-/

namespace Uniruledness.AbelianCover

open unitInterval Uniruledness.AppendixA

noncomputable section

private theorem complex_argument_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {θ φ : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) = z / (‖z‖ : ℂ))
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) = w / (‖w‖ : ℂ)) :
    Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) = (z / w) / (‖z / w‖ : ℂ) := by
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθ, hφ, norm_div, Complex.ofReal_div]
  field_simp [hz, hw, hnz, hnw] <;> ring

private theorem toricBranchLineBranchValue_ne_zero (b : Fin 4) (z : toricBranchLinePunctured) :
    toricBranchLineBranchValue b z ≠ 0 := by
  intro h
  change z.val + toricBranchLineOffsets b = 0 at h
  exact z.property b (by linear_combination h)

/-- The three ratios to the denominator radical have this argument
increment on the rectangular meridian enclosing branch `Fin.rev j`. -/
def toricBranchRectangleRatioArgumentIncrement (j : Fin 4) (k : Fin 3) : ℝ :=
  (if k.castSucc = Fin.rev j then 2 * Real.pi else 0) -
    (if (3 : Fin 4) = Fin.rev j then 2 * Real.pi else 0)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The endpoint of a lift records the actual branch enclosed by the
rectangle, in the ordinary projective radical coordinates. -/
theorem normalizationRectangleMeridianLift_radical_endpoint (j : Fin 4)
    {x y : NormalizationUnramifiedComplexPoints} (p : Path x y)
    (hπ : ∀ t, normalizationComplexProjection (p t).val =
      toricComplexVertexMap 2 ![0, 1, (toricBranchLineRectangleCellLoop j t).val]) (k : Fin 3) :
    y.val.val.2.rep k.castSucc / y.val.val.2.rep 3 =
      (x.val.val.2.rep k.castSucc / x.val.val.2.rep 3) *
        Complex.exp ((((toricBranchRectangleRatioArgumentIncrement j k / 3 : ℝ) : ℂ)) * Complex.I) := by
  let q := toricBranchLineRectangleCellLoop j
  let z : C(I, Fin 3 → ℂ) := ⟨fun t => ![0, 1, (q t).val], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtype_val.comp q.continuous⟩
  have hLoop : z 1 = z 0 := by
    change (![0, 1, (q 1).val] : Fin 3 → ℂ) = ![0, 1, (q 0).val]
    rw [q.source, q.target]
  obtain ⟨F, hF, hFInc⟩ := toricBranchLineRectangleCell_has_argumentLift j k.castSucc
  obtain ⟨G, hG, hGInc⟩ := toricBranchLineRectangleCell_has_argumentLift j 3
  have hInc : (F - G) 1 - (F - G) 0 = toricBranchRectangleRatioArgumentIncrement j k := by
    change (F 1 - G 1) - (F 0 - G 0) = _
    rw [show (F 1 - G 1) - (F 0 - G 0) = (F 1 - F 0) - (G 1 - G 0) by ring, hFInc, hGInc] <;> rfl
  have hAngle (t : I) :
      let w := MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ 2 k.castSucc) /
        MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ 2 3)
      Complex.exp (((F - G) t : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
    have hVal (b : Fin 4) : MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ 2 b) =
        toricBranchLineBranchValue b (q t) :=
      toricBranchLine_affine_branch_value b (q t).val
    change Complex.exp (((F t - G t : ℝ) : ℂ) * Complex.I) =
      (MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ 2 k.castSucc) /
        MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ 2 3)) / _
    simp only [hVal]
    exact complex_argument_div (toricBranchLineBranchValue_ne_zero k.castSucc (q t))
      (toricBranchLineBranchValue_ne_zero 3 (q t)) (hF t) (hG t)
  have h := normalizationComplexAffineLift_radical_endpoint_of_angle 2 p z hπ hLoop k (F - G) hAngle
  rw [hInc] at h
  exact h

private def positiveCubeRootValue : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

/-- The cube root with argument `2π/3`. -/
def normalizationPositiveCubeRoot : rootsOfUnity 3 ℂ :=
  ⟨Units.mk0 positiveCubeRootValue (Complex.exp_ne_zero _), (mem_rootsOfUnity' _ _).mpr (by
    change positiveCubeRootValue ^ 3 = 1
    have h : positiveCubeRootValue = Complex.exp (2 * Real.pi * Complex.I / 3) := by
      unfold positiveCubeRootValue
      congr 1
      push_cast
      ring
    rw [h]
    exact (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one)⟩

set_option maxHeartbeats 10000000 in
private theorem rectangle_phase_eq_branchMultiplier (j : Fin 4) (k : Fin 3) :
    Complex.exp ((((toricBranchRectangleRatioArgumentIncrement j k / 3 : ℝ) : ℂ)) * Complex.I) =
      ((normalizationComplexBranchMultiplier (Fin.rev j) normalizationPositiveCubeRoot k).val : ℂ) := by
  by_cases hj : Fin.rev j = 3
  · have hK : k.castSucc ≠ Fin.rev j := by
      rw [hj]
      exact ne_of_lt k.castSucc_lt_last
    rw [toricBranchRectangleRatioArgumentIncrement, if_neg hK, if_pos hj.symm,
      normalizationComplexBranchMultiplier, if_pos hj]
    change Complex.exp ((((0 - 2 * Real.pi) / 3 : ℝ) : ℂ) * Complex.I) = positiveCubeRootValue⁻¹
    rw [show (((0 - 2 * Real.pi) / 3 : ℝ) : ℂ) * Complex.I = -(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring, Complex.exp_neg]
    rfl
  · by_cases hk : k.castSucc = Fin.rev j
    · rw [toricBranchRectangleRatioArgumentIncrement, if_pos hk, if_neg (Ne.symm hj),
        normalizationComplexBranchMultiplier, if_neg hj, if_pos hk, sub_zero]
      rfl
    · rw [toricBranchRectangleRatioArgumentIncrement, if_neg hk, if_neg (Ne.symm hj),
        normalizationComplexBranchMultiplier, if_neg hj, if_neg hk, sub_self, zero_div,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lifting a rectangular meridian gives the deck action of the positive
cube root on its own branch radical. -/
theorem normalizationRectangleMeridianLift_endpoint_eq_smul (j : Fin 4)
    {x y : NormalizationUnramifiedComplexPoints} (p : Path x y)
    (hπ : ∀ t, normalizationComplexProjection (p t).val =
      toricComplexVertexMap 2 ![0, 1, (toricBranchLineRectangleCellLoop j t).val]) :
    y = normalizationComplexBranchMultiplier (Fin.rev j) normalizationPositiveCubeRoot • x := by
  let q := toricBranchLineRectangleCellLoop j
  let z (t : I) : Fin 3 → ℂ := ![0, 1, (q t).val]
  let g := normalizationComplexBranchMultiplier (Fin.rev j) normalizationPositiveCubeRoot
  have hAt (t : I) : (p t).val.val.2.rep 3 ≠ 0 := by
    have hD : toricComplexVertexMap 2 (z t) ∈ toricComplexBranchComplement := by
      rw [← hπ t]
      exact (p t).property
    have hNZ := (toricComplexBranchComplement_chart 2 _ (toricComplexVertexMap_schemePoint 2) _).mp hD
    exact (normalizationComplexAffineRadicalRep_cube_cross 2 (z t) (p t).val (hπ t) hNZ).1 3
  have hx : x.val.val.2.rep 3 ≠ 0 := by simpa only [p.source] using hAt 0
  have hy : y.val.val.2.rep 3 ≠ 0 := by simpa only [p.target] using hAt 1
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · have h0 := hπ 0
    have h1 := hπ 1
    change normalizationComplexProjection (p 0).val = toricComplexVertexMap 2 ![0, 1, (q 0).val] at h0
    change normalizationComplexProjection (p 1).val = toricComplexVertexMap 2 ![0, 1, (q 1).val] at h1
    rw [p.source, q.source] at h0
    rw [p.target, q.target] at h1
    exact congrArg Subtype.val (h1.trans h0.symm)
  · let v (k : Fin 3) := x.val.val.2.rep k.castSucc / x.val.val.2.rep 3
    let w (k : Fin 3) := y.val.val.2.rep k.castSucc / y.val.val.2.rep 3
    change y.val.val.2 = complexProjectiveDiagonal (homogeneousMultiplier g) x.val.val.2
    have hX : branchComplexProjectiveChart (Equiv.refl (Fin 4)) v = x.val.val.2 :=
      branchComplexProjectiveChart_refl_ratios _ hx
    have hY : branchComplexProjectiveChart (Equiv.refl (Fin 4)) w = y.val.val.2 :=
      branchComplexProjectiveChart_refl_ratios _ hy
    rw [← hX, ← hY, branchComplexProjectiveChart_diagonal]
    apply congrArg (branchComplexProjectiveChart (Equiv.refl (Fin 4)))
    funext k
    have h := normalizationRectangleMeridianLift_radical_endpoint j p hπ k
    rw [rectangle_phase_eq_branchMultiplier] at h
    change w k = ((homogeneousMultiplier g k.castSucc : ℂ) /
      (homogeneousMultiplier g (Fin.last 3) : ℂ)) * v k
    simp only [homogeneousMultiplier, Fin.lastCases_castSucc, Fin.lastCases_last, Units.val_one, div_one]
    simpa only [mul_comm] using h

end

end Uniruledness.AbelianCover
