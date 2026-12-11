import Uniruledness.AbelianCover.NormalizationComplexAffineLiftAngles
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
    change Complex.exp (((F t - G t : ℝ) : ℂ) * Complex.I) =
      (MvPolynomial.aeval (![0, 1, (q t).val] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 2 k.castSucc) /
        MvPolynomial.aeval (![0, 1, (q t).val] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 2 3)) / _
    simp only [toricBranchLine_affine_branch_value]
    exact complex_argument_div (toricBranchLineBranchValue_ne_zero k.castSucc (q t))
      (toricBranchLineBranchValue_ne_zero 3 (q t)) (hF t) (hG t)
  have h := normalizationComplexAffineLift_radical_endpoint_of_angle 2 p z hπ hLoop k (F - G) hAngle
  rw [hInc] at h
  exact h

end

end Uniruledness.AbelianCover
