import Mathlib.Analysis.Calculus.ContDiff.Operations
import Uniruledness.AbelianCover.FermatProductScalarCurvature

/-!
# Regularity of Christoffel symbols of a twice differentiable metric
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The determinant is as regular as the matrix coefficients. -/
theorem coordinateMatrixDet_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Matrix I I ℝ} {x : X} {n : ℕ∞ω}
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x) :
    ContDiffAt ℝ n (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _ => hg (σ i) i))

/-- The inverse coefficients are as regular as the matrix family near
any nonsingular matrix. -/
theorem coordinateMatrixInverse_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Matrix I I ℝ} {x : X} {n : ℕ∞ω}
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x) (hDet : IsUnit (g x).det)
    (i j : I) : ContDiffAt ℝ n (fun y => (g y)⁻¹ i j) x := by
  have hAdj : ContDiffAt ℝ n (fun y => ((g y).updateRow j (Pi.single i 1)).det) x := by
    apply coordinateMatrixDet_contDiffAt
    intro a b
    by_cases h : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using (contDiffAt_const (c := (Pi.single i 1 : I → ℝ) b))
    · simpa only [Matrix.updateRow_ne h] using hg a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  exact ((coordinateMatrixDet_contDiffAt hg).inv (isUnit_iff_ne_zero.mp hDet)).mul hAdj

private theorem coordinateMetricDerivative_contDiffAt {g : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ}
    {n : ℕ∞ω} (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun y => g y i j) x) (i j k : I) :
    ContDiffAt ℝ n (fun y => metricCoordinateDerivative g y i j k) x :=
  (hg j k).fderiv_right_succ.clm_apply contDiffAt_const

/-- Coordinate Christoffel symbols are one derivative less regular than
the coefficients of a nonsingular metric. -/
theorem coordinateChristoffel_contDiffAt_of_succ
    {g : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ} {n : ℕ∞ω}
    (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun y => g y i j) x) (hDet : IsUnit (g x).det) (k i j : I) :
    ContDiffAt ℝ n (fun y => coordinateChristoffel g y k i j) x := by
  unfold coordinateChristoffel
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro l _
  have hInv := coordinateMatrixInverse_contDiffAt
    (fun s t => (hg s t).of_le le_self_add) hDet k l
  exact hInv.mul (((coordinateMetricDerivative_contDiffAt hg i j l).add
    (coordinateMetricDerivative_contDiffAt hg j i l)).sub (coordinateMetricDerivative_contDiffAt hg l i j))

/-- A twice continuously differentiable nonsingular matrix metric has
continuously differentiable coordinate Christoffel symbols. -/
theorem coordinateChristoffel_contDiffAt {g : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (hDet : IsUnit (g x).det) (k i j : I) :
    ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y k i j) x := by
  apply coordinateChristoffel_contDiffAt_of_succ _ hDet
  intro a b
  convert hg a b using 1; norm_num

/-- Jointly twice continuously differentiable coefficients with nonsingular
value have differentiable coefficients and nonsingular values nearby. -/
theorem coordinateMatrix_eventually_nonsingular_differentiable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → Matrix I I ℝ} {x : X}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) (hDet : IsUnit (g x).det) :
    ∀ᶠ y in 𝓝 x, IsUnit (g y).det ∧ ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y := by
  have hNear := (coordinateMatrixDet_contDiffAt hg).continuousAt.eventually
    (isOpen_compl_singleton.eventually_mem (isUnit_iff_ne_zero.mp hDet))
  have hC : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) y :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (hg i j).eventually (by norm_num)))
  filter_upwards [hNear, hC] with y hy hs
  exact ⟨isUnit_iff_ne_zero.mpr hy, fun i j => (hs i j).differentiableAt (by norm_num)⟩

theorem coordinateScalarCurvature_product_const_of_contDiffAt
    {J : Type*} [Fintype J] [DecidableEq J]
    (g : (I → ℝ) → Matrix I I ℝ) (h : Matrix J J ℝ) (x : I ⊕ J → ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) (firstCoordinateProjection x))
    (hDet : IsUnit (g (firstCoordinateProjection x)).det) (hh : IsUnit h.det) :
    coordinateScalarCurvature (productCoordinateMetric g (fun _ => h))
      (coordinateChristoffel (productCoordinateMetric g (fun _ => h))) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection x) :=
  coordinateScalarCurvature_product_const_local g h x
    (coordinateMatrix_eventually_nonsingular_differentiable hg hDet) hh
    (fun k i j => (coordinateChristoffel_contDiffAt hg hDet k i j).differentiableAt (by norm_num))

local instance : ChartedSpace ℂ fermatProjectiveComplexCurve := fermatTranslationChartedSpace

/-- For a regular metric in the first chart, the Fermat product
preserves its scalar curvature. -/
theorem fermatProductCoordinateScalarCurvature_eq_of_contDiffAt
    (g : (I → ℝ) → Matrix I I ℝ) (p : fermatProjectiveComplexCurve) (x : I ⊕ Fin 2 → ℝ)
    (hF : fermatRealCoordinateEquiv (secondCoordinateProjection x) ∈ (chartAt ℂ p).target)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) (firstCoordinateProjection x))
    (hDet : IsUnit (g (firstCoordinateProjection x)).det) :
    coordinateScalarCurvature (productCoordinateMetric g (fermatCoordinateMetric p))
      (coordinateChristoffel (productCoordinateMetric g (fermatCoordinateMetric p))) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection x) :=
  fermatProductCoordinateScalarCurvature_eq g p x hF
    (coordinateMatrix_eventually_nonsingular_differentiable hg hDet)
    (fun k i j => (coordinateChristoffel_contDiffAt hg hDet k i j).differentiableAt (by norm_num))

end

end Uniruledness.AbelianCover
