import Uniruledness.AbelianCover.HermitianCurvaturePairing
import Uniruledness.AbelianCover.HermitianLineCurvature
import Uniruledness.AbelianCover.PositiveHermitianDeterminant

/-!
# The determinant curvature of a block product Hermitian metric
-/

namespace Uniruledness.AbelianCover

open Matrix Set Filter Complex
open scoped BigOperators ComplexOrder ContDiff Topology

noncomputable section

variable {E F I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem hermitianDeterminant_im_zero {H : Matrix I I ℂ} (h : H.IsHermitian) :
    H.det.im = 0 := by
  have hp : ((∏ i, h.eigenvalues i : ℝ) : ℂ) = ∏ i, (h.eigenvalues i : ℂ) :=
    map_prod Complex.ofRealHom _ _
  exact (congrArg Complex.im (h.det_eq_prod_eigenvalues.trans hp.symm)).trans (Complex.ofReal_im _)

omit [DecidableEq I] [DecidableEq J] in
/-- Combining two positive definite Hermitian blocks gives a positive
definite Hermitian matrix on the product coordinates. -/
theorem hermitianFromBlocks_posDef {H : Matrix I I ℂ} {K : Matrix J J ℂ}
    (hH : H.PosDef) (hK : K.PosDef) : (Matrix.fromBlocks H 0 0 K).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    simp [hH.isHermitian, hK.isHermitian]
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have hX : x = Sum.elim u v := (Sum.elim_comp_inl_inr x).symm
  have hStar : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
    funext i
    cases i <;> rfl
  rw [hX, hStar, Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hx
      rw [hX, hu, hv]
      funext i
      cases i <;> rfl
    rw [hu, star_zero, zero_dotProduct, zero_add]
    exact hK.dotProduct_mulVec_pos hv
  · exact add_pos_of_pos_of_nonneg (hH.dotProduct_mulVec_pos hu) (hK.posSemidef.dotProduct_mulVec_nonneg v)

/-- The real determinant of the combined Hermitian blocks is the
product of the real determinants. -/
theorem hermitianFromBlocks_det_re {H : Matrix I I ℂ} {K : Matrix J J ℂ}
    (hH : H.IsHermitian) :
    (Matrix.fromBlocks H 0 0 K).det.re = H.det.re * K.det.re := by
  rw [Matrix.det_fromBlocks_zero₂₁, Complex.mul_re, hermitianDeterminant_im_zero hH, zero_mul, sub_zero]

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In product coordinates the curvature of the determinant of a block
Hermitian metric is the sum of the pullbacks of the factor curvatures. -/
theorem hermitianLogDeterminantCurvature_fromBlocks
    (H : E → Matrix I I ℂ) (K : F → Matrix J J ℂ) (z : E × F)
    (hH : ∀ i j, ContDiffAt ℝ 2 (fun x => H x i j) z.1)
    (hK : ∀ i j, ContDiffAt ℝ 2 (fun y => K y i j) z.2)
    (hPosH : ∀ᶠ x in 𝓝 z.1, (H x).PosDef) (hPosK : ∀ᶠ y in 𝓝 z.2, (K y).PosDef) :
    hermitianLogDeterminantCurvature (fun w : E × F => Matrix.fromBlocks (H w.1) 0 0 (K w.2)) z =
      (hermitianLogDeterminantCurvature H z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) +
      (hermitianLogDeterminantCurvature K z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F) := by
  let f (x : E) := Real.log (H x).det.re
  let g (y : F) := Real.log (K y).det.re
  have hf : ContDiffAt ℝ 2 f z.1 := logPositiveHermitianDeterminant_contDiffAt hH hPosH.self_of_nhds
  have hg : ContDiffAt ℝ 2 g z.2 := logPositiveHermitianDeterminant_contDiffAt hK hPosK.self_of_nhds
  have hF : ContDiffAt ℝ 2 (f ∘ Prod.fst : E × F → ℝ) z := hf.comp z contDiffAt_fst
  have hG : ContDiffAt ℝ 2 (g ∘ Prod.snd : E × F → ℝ) z := hg.comp z contDiffAt_snd
  have hFst : ContinuousAt (Prod.fst : E × F → E) z := continuousAt_fst
  have hSnd : ContinuousAt (Prod.snd : E × F → F) z := continuousAt_snd
  have hLog : (fun w : E × F => Real.log (Matrix.fromBlocks (H w.1) 0 0 (K w.2)).det.re) =ᶠ[𝓝 z]
      (fun w : E × F => f w.1 + g w.2) := by
    filter_upwards [hFst.eventually hPosH, hSnd.eventually hPosK] with w hP hQ
    change Real.log (Matrix.fromBlocks (H w.1) 0 0 (K w.2)).det.re = _
    rw [hermitianFromBlocks_det_re hP.isHermitian]
    exact Real.log_mul (positiveHermitianDeterminant_re_pos hP).ne'
      (positiveHermitianDeterminant_re_pos hQ).ne'
  have hDX : fderiv ℝ (Prod.fst : E × F → E) z = ContinuousLinearMap.fst ℝ E F :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.fderiv
  have hDY : fderiv ℝ (Prod.snd : E × F → F) z = ContinuousLinearMap.snd ℝ E F :=
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.fderiv
  have hX := extDeriv_complexPotentialOneForm_comp_of_holomorphic (u := (Prod.fst : E × F → E)) hf
    (analyticAt_fst (𝕜 := ℂ) (p := z))
  have hY := extDeriv_complexPotentialOneForm_comp_of_holomorphic (u := (Prod.snd : E × F → F)) hg
    (analyticAt_snd (𝕜 := ℂ) (p := z))
  unfold hermitianLogDeterminantCurvature
  rw [conjugatePotentialCurvature_congr hLog]
  change extDeriv (complexPotentialOneForm (fun w => (f ∘ Prod.fst) w + (g ∘ Prod.snd) w)) z = _
  rw [extDeriv_complexPotentialOneForm_add hF hG, hX, hY, hDX, hDY]

end

end Uniruledness.AbelianCover
