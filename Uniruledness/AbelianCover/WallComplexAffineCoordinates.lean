import Uniruledness.AbelianCover.ComplexPositiveFormPullback
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AbelianCover.WallPositiveDiskArea
import Uniruledness.AppendixA.ClosedAffineComplexPoints
import Uniruledness.AppendixA.WallGeometricOverlap

/-!
# Ordinary affine coordinates of the wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- In a maximal affine chart a wall is the coordinate axis for the
third ray. This is its ordinary complex parametrization. -/
def wallComplexAffineAxis (w : WallIndex) (e : Fin 2) : ℂ →L[ℂ] V :=
  ContinuousLinearMap.pi fun j => if j = wallAxis w e then ContinuousLinearMap.id ℂ ℂ else 0

theorem wallComplexAffineAxis_apply (w : WallIndex) (e : Fin 2) (z : ℂ) (j : Fin 3) :
    wallComplexAffineAxis w e z j = if j = wallAxis w e then z else 0 := by
  by_cases h : j = wallAxis w e <;> simp [wallComplexAffineAxis, h]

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
  rw [wallAffineChart_comp]
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval z).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (wallChartEvaluation ℂ w e).toRingHom) ≫ maximalChartInclusion ℂ i =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (wallComplexAffineAxis w e z)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ maximalChartInclusion ℂ i
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun F : ChartRing ℂ (chartFacets i) →ₐ[ℂ] ℂ =>
    Spec.map (CommRingCat.ofHom F.toRingHom) ≫ maximalChartInclusion ℂ i) hf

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
