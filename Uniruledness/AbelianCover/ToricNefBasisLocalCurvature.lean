import Uniruledness.AbelianCover.ToricNefBasisLocalCoordinates
import Uniruledness.AbelianCover.ProjectiveMetricLocalPositivity

/-!
# Positive local curvature for any positive combination of the nef basis forms
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The normalized affine coordinates of the linear system at a vertex,
with the distinguished constant section removed. -/
abbrev ToricNefAffineIndex (k : Fin 3) (i : MaximalChart) :=
  {j : ToricNefSectionIndex k // j ≠ toricNefVertexSectionIndex k i}

def toricNefLocalAffineCoordinates (k : Fin 3) (i : MaximalChart) (z : V) (j : ToricNefAffineIndex k i) : ℂ :=
  toricNefLocalSections k i z j.val

theorem toricNefLocalAffineCoordinates_analyticAt (k : Fin 3) (i : MaximalChart) (z : V) :
    AnalyticAt ℂ (toricNefLocalAffineCoordinates k i) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (analyticAt_pi_iff.mp (toricNefLocalSections_analyticAt k i z)) j.val

/-- Removing the constant pivot does not remove the affine coordinates
provided by the global edge sections. -/
theorem toricNefLocalAffineCoordinates_jointlyImmersive (i : MaximalChart) (z v : V) (hv : v ≠ 0) :
    ∃ k : Fin 3, fderiv ℂ (toricNefLocalAffineCoordinates k i) z v ≠ 0 := by
  by_contra! hZero
  apply hv
  ext r
  obtain ⟨k,hk⟩ := exists_toricNefBasisEdgeWeight_feasible i r
  let j : ToricNefAffineIndex k i := ⟨⟨Sum.inr (i,r),hk⟩,by
    intro he
    have h := congrArg Subtype.val he
    cases h⟩
  let π : (ToricNefAffineIndex k i → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hFun : π ∘ toricNefLocalAffineCoordinates k i = fun y : V => y r := by
    funext y
    exact toricNefLocalSections_edge k i r hk y
  have hD := π.hasFDerivAt.comp z (toricNefLocalAffineCoordinates_analyticAt k i z).differentiableAt.hasFDerivAt
  rw [hFun] at hD
  have hF := hD.fderiv
  rw [show fderiv ℂ (fun y : V => y r) z = ContinuousLinearMap.proj r from
    (ContinuousLinearMap.proj r : V →L[ℂ] ℂ).hasFDerivAt.fderiv] at hF
  have hApply := DFunLike.congr_fun hF v
  change v r = π (fderiv ℂ (toricNefLocalAffineCoordinates k i) z v) at hApply
  rw [hZero k,_root_.map_zero] at hApply
  exact hApply

/-- The squared values of the global sections in the local frame of a
nef basis bundle give a positive Hermitian metric density. -/
def toricNefLocalDensity (k : Fin 3) (i : MaximalChart) (z : V) : ℝ :=
  projectiveHomogeneousNormSq (toricNefLocalSections k i z)

theorem toricNefLocalDensity_eq_coordinateNorm (k : Fin 3) (i : MaximalChart) (z : V) :
    toricNefLocalDensity k i z = projectiveCoordinateNorm (toricNefLocalAffineCoordinates k i z) :=
  projectiveHomogeneousNormSq_eq_coordinateNorm _ (toricNefVertexSectionIndex k i) (toricNefLocalSections_vertex k i z)

theorem toricNefLocalDensity_pos (k : Fin 3) (i : MaximalChart) (z : V) : 0 < toricNefLocalDensity k i z := by
  rw [toricNefLocalDensity_eq_coordinateNorm]
  exact projectiveCoordinateNorm_pos _

theorem toricNefLocalDensity_smooth (k : Fin 3) (i : MaximalChart) : ContDiff ℝ ∞ (toricNefLocalDensity k i) := by
  have hFun : toricNefLocalDensity k i = projectiveCoordinateNorm ∘ toricNefLocalAffineCoordinates k i :=
    funext (toricNefLocalDensity_eq_coordinateNorm k i)
  rw [hFun]
  have hCoord : ContDiff ℂ ∞ (toricNefLocalAffineCoordinates k i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (toricNefLocalAffineCoordinates_analyticAt k i x).contDiffAt
  exact projectiveCoordinateNorm_smooth.comp (hCoord.restrict_scalars ℝ)

/-- The curvature of a basis-bundle metric is the pullback of the
standard positive projective curvature in its affine coordinates. -/
theorem toricNefLocalCurvature_eq_pullback (k : Fin 3) (i : MaximalChart) (z : V) :
    let f := toricNefLocalAffineCoordinates k i
    hermitianLineCurvature (toricNefLocalDensity k i) z =
      (extDeriv (complexPotentialOneForm projectiveCoordinatePotential) (f z)).compContinuousLinearMap
        ((fderiv ℂ f z).restrictScalars ℝ) := by
  let f := toricNefLocalAffineCoordinates k i
  have hFun : toricNefLocalDensity k i = projectiveCoordinateNorm ∘ f := funext (toricNefLocalDensity_eq_coordinateNorm k i)
  rw [hFun]
  have hLog : ContDiffAt ℝ 2 (projectiveCoordinatePotential : (ToricNefAffineIndex k i → ℂ) → ℝ) (f z) :=
    (projectiveCoordinateNorm_smooth.contDiffAt.of_le (by simp)).log (projectiveCoordinateNorm_pos (f z)).ne'
  have hF := toricNefLocalAffineCoordinates_analyticAt k i z
  exact (extDeriv_complexPotentialOneForm_comp_of_holomorphic hLog hF).trans
    (by rw [hF.differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv])

theorem toricNefLocalCurvature_complexLine_nonneg (k : Fin 3) (i : MaximalChart) (z v : V) :
    0 ≤ hermitianLineCurvature (toricNefLocalDensity k i) z ![v,Complex.I • v] := by
  let f := toricNefLocalAffineCoordinates k i
  let L := fderiv ℂ f z
  rw [toricNefLocalCurvature_eq_pullback]
  have hV : (fun j : Fin 2 => L (![v,Complex.I • v] j)) = ![L v,Complex.I • L v] := by
    funext j
    fin_cases j <;> simp
  change 0 ≤ extDeriv (complexPotentialOneForm projectiveCoordinatePotential) (f z)
    (fun j : Fin 2 => L (![v,Complex.I • v] j))
  rw [hV]
  by_cases h : L v = 0
  · rw [h,smul_zero]
    exact (le_of_eq (ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (by rfl) Fin.zero_ne_one).symm)
  · exact (projectiveCoordinatePotential_complexLine_pos (f z) (L v) h).le

theorem toricNefLocalCurvature_complexLine_pos (k : Fin 3) (i : MaximalChart) (z v : V)
    (h : fderiv ℂ (toricNefLocalAffineCoordinates k i) z v ≠ 0) :
    0 < hermitianLineCurvature (toricNefLocalDensity k i) z ![v,Complex.I • v] := by
  let f := toricNefLocalAffineCoordinates k i
  let L := fderiv ℂ f z
  rw [toricNefLocalCurvature_eq_pullback]
  have hV : (fun j : Fin 2 => L (![v,Complex.I • v] j)) = ![L v,Complex.I • L v] := by
    funext j
    fin_cases j <;> simp
  change 0 < extDeriv (complexPotentialOneForm projectiveCoordinatePotential) (f z)
    (fun j : Fin 2 => L (![v,Complex.I • v] j))
  rw [hV]
  exact projectiveCoordinatePotential_complexLine_pos (f z) (L v) h

/-- On every vertex chart, every strictly positive linear combination
of the three nef basis curvatures is positive on complex lines. -/
theorem toricNefLocalCurvature_positiveCombination (i : MaximalChart) (z : V)
    (a : Fin 3 → ℝ) (ha : ∀ k, 0 < a k) :
    PositiveOnComplexLines (∑ k : Fin 3, a k • hermitianLineCurvature (toricNefLocalDensity k i) z) := by
  intro v hv
  obtain ⟨k,hk⟩ := toricNefLocalAffineCoordinates_jointlyImmersive i z v hv
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (toricNefLocalCurvature_complexLine_nonneg j i z v))
    ⟨k,Finset.mem_univ _,mul_pos (ha k) (toricNefLocalCurvature_complexLine_pos k i z v hk)⟩

end
end Uniruledness.AbelianCover
