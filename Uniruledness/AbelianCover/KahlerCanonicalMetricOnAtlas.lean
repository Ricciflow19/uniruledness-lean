import Uniruledness.AbelianCover.KahlerMetricFrameChange
import Uniruledness.AbelianCover.HermitianMatrixFromKahlerForm
import Uniruledness.AbelianCover.RealOneOneChartClasses
import Uniruledness.AbelianCover.PositiveHermitianDeterminant
import Uniruledness.AbelianCover.HermitianCurvaturePairing

/-!
# Kähler metrics induce Hermitian metrics on the canonical line
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ
private abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X [⋀^Fin 2]→L[ℝ] ℝ

/-- Use a fixed complex coordinate basis to write a real alternating
two-form on a complex vector space. -/
def kahlerFormInCoordinates (e : V (I := I) ≃L[ℂ] E) (η : Form E) : Form (V (I := I)) :=
  η.compContinuousLinearMap (e.toContinuousLinearMap.restrictScalars ℝ)

omit [DecidableEq I] in
private theorem kahlerFormInCoordinates_apply (e : V (I := I) ≃L[ℂ] E) (η : Form E) (u v : V (I := I)) :
    kahlerFormInCoordinates e η ![u, v] = η ![e u, e v] := by
  change η (e ∘ ![u, v]) = _
  congr 1
  funext j
  fin_cases j <;> rfl

omit [DecidableEq I] in
theorem kahlerFormInCoordinates_invariant (e : V (I := I) ≃L[ℂ] E) (η : Form E)
    (hJ : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (u v : V (I := I)) :
    kahlerFormInCoordinates e η ![Complex.I • u, Complex.I • v] =
      kahlerFormInCoordinates e η ![u, v] := by
  rw [kahlerFormInCoordinates_apply, kahlerFormInCoordinates_apply]
  rw [e.map_smul, e.map_smul, hJ]

variable {M J : Type*} [TopologicalSpace M]
  {c : J → OpenPartialHomeomorph M E} {A : J → J → E → E →L[ℂ] E}

/-- The Hermitian matrix of the Kähler form in each chart and in
a fixed complex coordinate basis of the model space. -/
def atlasKahlerHermitianMatrix (e : V (I := I) ≃L[ℂ] E) (η : closedChartTwoForms c A) (j : J)
    (x : E) : Matrix I I ℂ := hermitianMatrixFromKahlerForm (kahlerFormInCoordinates e (η.val j x))

theorem atlasKahlerHermitianMatrix_posDef (e : V (I := I) ≃L[ℂ] E) (η : closedChartTwoForms c A)
    (hJ : η ∈ realOneOneChartForms c A)
    (hp : ∀ j x, x ∈ (c j).target → PositiveOnComplexLines (η.val j x))
    (j : J) (x : E) (hx : x ∈ (c j).target) :
    (atlasKahlerHermitianMatrix e η j x).PosDef :=
  hermitianMatrixFromKahlerForm_posDef _ (kahlerFormInCoordinates_invariant e _ (hJ j x hx))
    (positiveOnComplexLines_pullback (hp j x hx) e.toContinuousLinearMap e.injective)

theorem atlasKahlerHermitianMatrix_contDiffOn (e : V (I := I) ≃L[ℂ] E)
    (η : closedChartTwoForms c A) (j : J) :
    ContDiffOn ℝ ∞ (atlasKahlerHermitianMatrix e η j) (c j).target := by
  let L : Form E →L[ℝ] Form (V (I := I)) := compContinuousLinearMapCLM (e.toContinuousLinearMap.restrictScalars ℝ)
  exact hermitianMatrixFromKahlerForm_contDiffOn (L.contDiff.comp_contDiffOn
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) j))

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem atlasKahlerHermitianMatrix_congruence (e : V (I := I) ≃L[ℂ] E)
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (i j : J) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    let T := (c i).symm.trans (c j)
    let D := e.symm.toContinuousLinearMap.comp ((A i j x).comp e.toContinuousLinearMap)
    let P := D.toLinearMap.toMatrix'
    atlasKahlerHermitianMatrix e η i x = Pᴴ * atlasKahlerHermitianMatrix e η j (T x) * P := by
  intro T D P
  have hx' : T x ∈ (c j).target := (T.map_source hx).1
  apply hermitianCoordinateMatrix_eq_of_twoForm_pullback _ _ _
    (kahlerFormInCoordinates e (η.val i x)) (kahlerFormInCoordinates e (η.val j (T x)))
    (hermitianMatrixFromKahlerForm_assoc _ (kahlerFormInCoordinates_invariant e _ (hJ i x hx.1)))
    (hermitianMatrixFromKahlerForm_assoc _ (kahlerFormInCoordinates_invariant e _ (hJ j (T x) hx')))
  intro u v
  have hD (w : V (I := I)) : P *ᵥ w = D w := by
    change Matrix.toLin' D.toLinearMap.toMatrix' w = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  rw [hD, hD, kahlerFormInCoordinates_apply, kahlerFormInCoordinates_apply]
  have hE (w : V (I := I)) : e (D w) = A i j x (e w) := e.apply_symm_apply _
  rw [hE, hE]
  have h := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) i j x hx
  change η.val i x = (η.val j (T x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) at h
  rw [h]
  change η.val j (T x) (((A i j x).restrictScalars ℝ) ∘ ![e u, e v]) = _
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem matrix_congruence_det_re (G P : Matrix I I ℂ) :
    (Pᴴ * G * P).det.re = Complex.normSq P.det * G.det.re := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have h : star P.det * G.det * P.det = (Complex.normSq P.det : ℂ) * G.det := by
    rw [Complex.normSq_eq_conj_mul_self]
    change star P.det * G.det * P.det = (star P.det * P.det) * G.det
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse determinant of a Kähler metric is a smooth positive
density transforming by the canonical line frame factors. -/
def atlasKahlerCanonicalMetric (e : V (I := I) ≃L[ℂ] E) (η : closedChartTwoForms c A)
    (hJ : η ∈ realOneOneChartForms c A)
    (hp : ∀ j x, x ∈ (c j).target → PositiveOnComplexLines (η.val j x))
    (g : J → J → E → ℂ)
    (hg : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → g i j x = ((A i j x).toLinearMap.det)⁻¹) :
    ChartHermitianLineMetric c g where
  density i x := (atlasKahlerHermitianMatrix e η i x).det.re⁻¹
  smooth i := by
    intro x hx
    have hM := atlasKahlerHermitianMatrix_contDiffOn e η i
    have hEntries (j k : I) : ContDiffAt ℝ ∞ (fun y => atlasKahlerHermitianMatrix e η i y j k) x :=
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp hM) j)) k).contDiffAt ((c i).open_target.mem_nhds hx)
    exact ((matrixDet_re_contDiffAt hEntries).inv (positiveHermitianDeterminant_re_pos
      (atlasKahlerHermitianMatrix_posDef e η hJ hp i x hx)).ne').contDiffWithinAt
  positive i x hx := inv_pos.mpr (positiveHermitianDeterminant_re_pos
    (atlasKahlerHermitianMatrix_posDef e η hJ hp i x hx))
  transition i j x hi hj := by
    let T := (c i).symm.trans (c j)
    let u := c i x
    have hu : u ∈ T.source := by
      refine ⟨(c i).map_source hi, ?_⟩
      change (c i).symm (c i x) ∈ (c j).source
      rwa [(c i).left_inv hi]
    have huv : T u = c j x := congrArg (c j) ((c i).left_inv hi)
    let D := e.symm.toContinuousLinearMap.comp ((A i j u).comp e.toContinuousLinearMap)
    let P := D.toLinearMap.toMatrix'
    have hM : atlasKahlerHermitianMatrix e η i u =
        Pᴴ * atlasKahlerHermitianMatrix e η j (c j x) * P := by
      have h := atlasKahlerHermitianMatrix_congruence e η hJ i j u hu
      change atlasKahlerHermitianMatrix e η i u = Pᴴ * atlasKahlerHermitianMatrix e η j (T u) * P at h
      rwa [huv] at h
    have hDet : P.det = (A i j u).toLinearMap.det := by
      rw [show P.det = D.toLinearMap.det from LinearMap.det_toMatrix' _]
      exact LinearMap.det_conj (A i j u).toLinearMap e.symm.toLinearEquiv
    change (atlasKahlerHermitianMatrix e η i u).det.re⁻¹ =
      (atlasKahlerHermitianMatrix e η j (c j x)).det.re⁻¹ * Complex.normSq (g i j u)
    rw [hM, matrix_congruence_det_re, hDet, hg i j u hu, Complex.normSq_inv, _root_.mul_inv_rev]

/-- The canonical curvature is the negative of the curvature of
the Hermitian determinant density. -/
theorem atlasKahlerCanonicalMetric_curvature_eq_neg (e : V (I := I) ≃L[ℂ] E)
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (hp : ∀ j x, x ∈ (c j).target → PositiveOnComplexLines (η.val j x))
    (g : J → J → E → ℂ)
    (hg : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → g i j x = ((A i j x).toLinearMap.det)⁻¹)
    (i : J) (x : E) (hx : x ∈ (c i).target) :
    hermitianLineCurvature ((atlasKahlerCanonicalMetric e η hJ hp g hg).density i) x =
      -hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix e η i) x := by
  let H := atlasKahlerHermitianMatrix e η i
  have hM := atlasKahlerHermitianMatrix_contDiffOn e η i
  have hEntries (j k : I) : ContDiffAt ℝ 2 (fun y => H y j k) x :=
    (((contDiffOn_pi.mp ((contDiffOn_pi.mp hM) j)) k).contDiffAt ((c i).open_target.mem_nhds hx)).of_le
      (by simp)
  have hLog := logPositiveHermitianDeterminant_contDiffAt hEntries (atlasKahlerHermitianMatrix_posDef e η hJ hp i x hx)
  change extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re⁻¹)) x =
    -extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x
  simp_rw [Real.log_inv]
  simpa only [neg_one_mul, neg_one_smul] using extDeriv_complexPotentialOneForm_const_mul (-1 : ℝ) hLog

end

end Uniruledness.AbelianCover
