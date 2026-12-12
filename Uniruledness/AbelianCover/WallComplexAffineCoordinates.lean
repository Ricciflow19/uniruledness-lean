import Uniruledness.AbelianCover.ComplexPositiveFormPullback
import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AbelianCover.WallPositiveDiskArea
import Uniruledness.AbelianCover.WallComplexAffineAxis
import Uniruledness.AppendixA.ClosedAffineComplexPoints
import Uniruledness.AppendixA.WallGeometricOverlap

/-!
# Ordinary affine coordinates of the wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The algebraic wall restriction and evaluation on the analytic axis agree. -/
theorem wallComplexAffineAxis_evaluation (w : WallIndex) (e : Fin 2) (z : ℂ)
    (r : ChartRing ℂ (chartFacets (wallChart w e))) :
    Polynomial.aeval z (wallChartEvaluation ℂ w e r) =
      toricComplexChartEvaluation (wallChart w e) (wallComplexAffineAxis w e z) r := by
  let i := wallChart w e
  let a := maximalChartRingEquiv ℂ i
  let f := (Polynomial.aeval z).comp (wallChartEvaluation ℂ w e)
  let g := (MvPolynomial.aeval (wallComplexAffineAxis w e z)).comp a.toAlgHom
  have h : f.comp a.symm.toAlgHom = g.comp a.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    have hX := maximalChartRingEquiv_rayEquation ℂ i j
    have hR : a.symm (MvPolynomial.X j) =
        rayEquation ℂ Finset.Subset.rfl (chartFacet i j) := by
      apply a.injective
      rw [a.apply_symm_apply]
      exact hX.symm
    change f (a.symm (MvPolynomial.X j)) = MvPolynomial.aeval (wallComplexAffineAxis w e z)
      (a (a.symm (MvPolynomial.X j)))
    rw [hR, hX, MvPolynomial.aeval_X, wallComplexAffineAxis_apply]
    change Polynomial.aeval z (wallChartEvaluation ℂ w e
      (rayEquation ℂ Finset.Subset.rfl (chartFacet i j))) = _
    rw [wallChartEvaluation_rayEquation]
    by_cases hj : j = wallAxis w e <;> simp [hj]
  have hf : f = g := by
    apply AlgHom.ext
    intro t
    have hAt := DFunLike.congr_fun h (a t)
    change f (a.symm (a t)) = g (a.symm (a t)) at hAt
    simpa only [a.symm_apply_apply] using hAt
  exact DFunLike.congr_fun hf r

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the algebraic affine wall chart at a complex number
agrees with evaluation on its ordinary complex coordinate axis. -/
theorem wallComplexAffineAxis_schemePoint (w : WallIndex) (e : Fin 2) (z : ℂ) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval z).toRingHom) ≫
      wallAffineChart ℂ w e ≫ wallCurveInclusion ℂ w =
    complexAffinePoint (wallComplexAffineAxis w e z) ≫ hBranchPolynomialChart ℂ (wallChart w e) := by
  let i := wallChart w e
  let a := maximalChartRingEquiv ℂ i
  let v := wallComplexAffineAxis w e z
  let evL : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval z
  let evR : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  let F := wallChartEvaluation ℂ w e
  let j := maximalChartInclusion ℂ i
  have hEval : evL.comp F = evR.comp a.toAlgHom :=
    AlgHom.ext fun r => wallComplexAffineAxis_evaluation w e z r
  have hComp :
      CommRingCat.ofHom F.toRingHom ≫ CommRingCat.ofHom evL.toRingHom =
        CommRingCat.ofHom a.toRingHom ≫ CommRingCat.ofHom evR.toRingHom := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : ChartRing ℂ (chartFacets i) →ₐ[ℂ] ℂ => CommRingCat.ofHom f.toRingHom) hEval
  calc
    _ = Spec.map (CommRingCat.ofHom evL.toRingHom) ≫ Spec.map (CommRingCat.ofHom F.toRingHom) ≫ j :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom evL.toRingHom) ≫ f) (wallAffineChart_comp ℂ w e)
    _ = Spec.map (CommRingCat.ofHom F.toRingHom ≫ CommRingCat.ofHom evL.toRingHom) ≫ j :=
      (Spec.map_comp_assoc (CommRingCat.ofHom F.toRingHom) (CommRingCat.ofHom evL.toRingHom) j).symm
    _ = Spec.map (CommRingCat.ofHom a.toRingHom ≫ CommRingCat.ofHom evR.toRingHom) ≫ j :=
      congrArg (fun f => Spec.map f ≫ j) hComp
    _ = _ := Spec.map_comp_assoc (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom evR.toRingHom) j

/-- Every positive complex two-form restricts to a strictly positive
area form in the actual affine wall coordinates. -/
theorem wallComplexAffineAxis_positive_area (w : WallIndex) (e : Fin 2)
    {ω : V [⋀^Fin 2]→L[ℝ] ℝ} (hω : PositiveOnComplexLines ω) (z : ℂ) :
    0 < (ω.compContinuousLinearMap (fderiv ℝ (wallComplexAffineAxis w e) z)) ![1, Complex.I] := by
  let L := wallComplexAffineAxis w e
  apply positiveOnComplexLines_holomorphicCurve_area hω L.differentiableAt
  rw [L.hasFDerivAt.fderiv]
  intro h
  have hAt := congrFun h (wallAxis w e)
  change wallComplexAffineAxis w e 1 (wallAxis w e) = 0 at hAt
  rw [wallComplexAffineAxis_apply, if_pos rfl] at hAt
  exact one_ne_zero hAt

/-- The restriction of a continuous positive form to the affine wall
has positive integral on the normalized disk. -/
theorem wallComplexAffineAxis_diskArea_pos (w : WallIndex) (e : Fin 2)
    (ω : V → V [⋀^Fin 2]→L[ℝ] ℝ) (hω : Continuous ω)
    (hPos : ∀ z, PositiveOnComplexLines (ω (wallComplexAffineAxis w e z))) :
    let L := wallComplexAffineAxis w e
    wallDiskArea (fun z => (ω (L z)).compContinuousLinearMap (L.restrictScalars ℝ) ![1, Complex.I]) > 0 := by
  let L := wallComplexAffineAxis w e
  apply wallDiskArea_pos
  · let v (j : Fin 2) := L (![1, Complex.I] j)
    let F := ContinuousAlternatingMap.apply ℝ V ℝ v
    change Continuous (fun z => F (ω (L z)))
    exact F.continuous.comp (hω.comp L.continuous)
  · intro z
    have h := wallComplexAffineAxis_positive_area w e (hPos z) z
    change 0 < (ω (L z)).compContinuousLinearMap (fderiv ℝ L z) ![1, Complex.I] at h
    rw [(L.hasFDerivAt.restrictScalars ℝ).fderiv] at h
    exact h

end

end Uniruledness.AbelianCover
