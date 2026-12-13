import Uniruledness.AbelianCover.CoordinateMetricRegularity

/-!
# Scalar curvature under diagonal affine coordinate changes
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

/-- Change coordinates by translating and scaling each coordinate separately. -/
def diagonalAffineCoordinates (b d x : V (I := I)) : V (I := I) := fun i => b i + d i * x i

/-- The metric pulled back by a diagonal affine map. -/
def diagonalAffineCoordinateMetric (g : V (I := I) → Matrix I I ℝ) (b d x : V (I := I)) : Matrix I I ℝ :=
  Matrix.of fun i j => d i * d j * g (diagonalAffineCoordinates b d x) i j

private def coordinateDilation (d : V (I := I)) : V (I := I) →L[ℝ] V (I := I) :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i

private theorem diagonalAffineCoordinateMetric_eq_mul (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) :
    diagonalAffineCoordinateMetric g b d x = diagonal d * g (diagonalAffineCoordinates b d x) * diagonal d := by
  ext i j
  simp only [diagonalAffineCoordinateMetric, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem diagonalAffineCoordinateMetric_isUnit_det (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) (hd : ∀ i, d i ≠ 0)
    (hG : IsUnit (g (diagonalAffineCoordinates b d x)).det) :
    IsUnit (diagonalAffineCoordinateMetric g b d x).det := by
  rw [diagonalAffineCoordinateMetric_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  apply IsUnit.mul (IsUnit.mul _ hG)
  all_goals exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

theorem diagonalAffineCoordinateMetric_isUnit_det_original (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) (hPullback : IsUnit (diagonalAffineCoordinateMetric g b d x).det) :
    IsUnit (g (diagonalAffineCoordinates b d x)).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hZero
  apply (isUnit_iff_ne_zero.mp hPullback)
  rw [diagonalAffineCoordinateMetric_eq_mul, Matrix.det_mul, Matrix.det_mul, hZero, mul_zero, zero_mul]

theorem diagonalAffineCoordinateMetric_contDiffAt (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) (n : ℕ∞ω) (i j : I)
    (hg : ContDiffAt ℝ n (fun y => g y i j) (diagonalAffineCoordinates b d x)) :
    ContDiffAt ℝ n (fun y => diagonalAffineCoordinateMetric g b d y i j) x := by
  have hP : ContDiffAt ℝ n (diagonalAffineCoordinates b d) x := by
    change ContDiffAt ℝ n (fun y => b + coordinateDilation d y) x
    exact contDiffAt_const.add (coordinateDilation d).contDiff.contDiffAt
  exact contDiffAt_const.mul (hg.comp x hP)

omit [DecidableEq I] in
private theorem diagonalAffineCoordinates_hasFDerivAt (b d x : V (I := I)) :
    HasFDerivAt (diagonalAffineCoordinates b d) (coordinateDilation d) x := by
  change HasFDerivAt (fun y => b + coordinateDilation d y) (coordinateDilation d) x
  exact (coordinateDilation d).hasFDerivAt.const_add b

omit [Fintype I] in
private theorem coordinateDilation_single (d : V (I := I)) (k : I) :
    coordinateDilation d (Pi.single k 1) = d k • (Pi.single k 1 : V (I := I)) := by
  ext i
  by_cases h : i = k <;> simp [coordinateDilation, h]

private theorem coordinatePartial_diagonalAffine (f : V (I := I) → ℝ) (b d x : V (I := I))
    (k : I) (c : ℝ) (hf : DifferentiableAt ℝ f (diagonalAffineCoordinates b d x)) :
    coordinatePartial (fun y => c * f (diagonalAffineCoordinates b d y)) x k =
      c * d k * coordinatePartial f (diagonalAffineCoordinates b d x) k := by
  have hComp := hf.hasFDerivAt.comp x (diagonalAffineCoordinates_hasFDerivAt b d x)
  have h := (hComp.const_mul c).fderiv
  change fderiv ℝ (fun y => c * f (diagonalAffineCoordinates b d y)) x = _ at h
  unfold coordinatePartial
  rw [h]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, coordinateDilation_single,
    map_smul, smul_eq_mul, mul_assoc]

private theorem diagonalAffineCoordinateMetric_inverse (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) (hd : ∀ i, d i ≠ 0)
    (hG : IsUnit (g (diagonalAffineCoordinates b d x)).det) (i j : I) :
    (diagonalAffineCoordinateMetric g b d x)⁻¹ i j =
      (d i)⁻¹ * (d j)⁻¹ * (g (diagonalAffineCoordinates b d x))⁻¹ i j := by
  let y := diagonalAffineCoordinates b d x
  let D := Matrix.diagonal d
  let E := Matrix.diagonal (fun k => (d k)⁻¹)
  have hDE : D * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]
  have hED : E * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]
  have hMat : diagonalAffineCoordinateMetric g b d x = D * g y * D := diagonalAffineCoordinateMetric_eq_mul g b d x
  have hInv : (D * g y * D)⁻¹ = E * (g y)⁻¹ * E := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = E * ((g y)⁻¹ * (E * D) * g y) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hED, Matrix.mul_one, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, hED]
  rw [hMat, hInv]
  simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal, y]
  ring

/-- The Christoffel symbols change by the expected diagonal factors. -/
theorem coordinateChristoffel_diagonalAffine (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) (hd : ∀ i, d i ≠ 0)
    (hG : IsUnit (g (diagonalAffineCoordinates b d x)).det)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (diagonalAffineCoordinates b d x))
    (k i j : I) :
    coordinateChristoffel (diagonalAffineCoordinateMetric g b d) x k i j =
      d i * d j * (d k)⁻¹ * coordinateChristoffel g (diagonalAffineCoordinates b d x) k i j := by
  let y := diagonalAffineCoordinates b d x
  have hPart (k i j : I) : metricCoordinateDerivative (diagonalAffineCoordinateMetric g b d) x k i j =
      d i * d j * d k * metricCoordinateDerivative g y k i j :=
    coordinatePartial_diagonalAffine (fun p => g p i j) b d x k (d i * d j) (hg i j)
  let A := d i * d j * (d k)⁻¹
  simp only [coordinateChristoffel, diagonalAffineCoordinateMetric_inverse g b d x hd hG, hPart]
  calc
    _ = (1 / 2 : ℝ) * ∑ l, A * ((g y)⁻¹ k l *
      (metricCoordinateDerivative g y i j l + metricCoordinateDerivative g y j i l -
        metricCoordinateDerivative g y l i j)) := by
      apply congrArg ((1 / 2 : ℝ) * ·)
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [A]
      field_simp [hd k, hd l]; ring
    _ = _ := by rw [← Finset.mul_sum]; dsimp only [A, y]; ring

omit [DecidableEq I] in
private theorem diagonalAffineRicci (d : V (I := I)) (hd : ∀ i, d i ≠ 0)
    (Γ : I → I → I → ℝ) (dΓ : I → I → I → I → ℝ) (i j : I) :
    ricciFromConnection (fun k i j => d i * d j * (d k)⁻¹ * Γ k i j)
      (fun l k i j => d i * d j * (d k)⁻¹ * d l * dΓ l k i j) i j =
      d i * d j * ricciFromConnection Γ dΓ i j := by
  simp only [ricciFromConnection, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add, mul_sub, Finset.mul_sum]
  have h₁ : d i * d j * (d k)⁻¹ * d k * dΓ k k i j = d i * d j * dΓ k k i j := by
    field_simp [hd k]
  have h₂ : d i * d k * (d k)⁻¹ * d j * dΓ j k i k = d i * d j * dΓ j k i k := by
    field_simp [hd k]
  rw [h₁, h₂]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  field_simp [hd k, hd l]

set_option maxHeartbeats 2400000 in
/-- Pullback by a diagonal affine coordinate diffeomorphism preserves
scalar curvature at the corresponding point. -/
theorem coordinateScalarCurvature_diagonalAffine (g : V (I := I) → Matrix I I ℝ)
    (b d x : V (I := I)) (hd : ∀ i, d i ≠ 0)
    (hG : IsUnit (g (diagonalAffineCoordinates b d x)).det)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) (diagonalAffineCoordinates b d x)) :
    coordinateScalarCurvature (diagonalAffineCoordinateMetric g b d)
      (coordinateChristoffel (diagonalAffineCoordinateMetric g b d)) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (diagonalAffineCoordinates b d x) := by
  let P := diagonalAffineCoordinates b d
  let y := P x
  have hNear := (diagonalAffineCoordinates_hasFDerivAt b d x).continuousAt.eventually
    (coordinateMatrix_eventually_nonsingular_differentiable hg hG)
  let Γ' (p : V (I := I)) (k i j : I) := d i * d j * (d k)⁻¹ * coordinateChristoffel g (P p) k i j
  have hConn : coordinateChristoffel (diagonalAffineCoordinateMetric g b d) =ᶠ[𝓝 x] Γ' := by
    filter_upwards [hNear] with p hp
    funext k i j
    exact coordinateChristoffel_diagonalAffine g b d p hd hp.1 hp.2 k i j
  have hD (l k i j : I) : connectionCoordinateDerivative (coordinateChristoffel (diagonalAffineCoordinateMetric g b d))
      x l k i j = d i * d j * (d k)⁻¹ * d l * connectionCoordinateDerivative (coordinateChristoffel g) y l k i j := by
    have hEq : (fun p => coordinateChristoffel (diagonalAffineCoordinateMetric g b d) p k i j) =ᶠ[𝓝 x]
        (fun p => Γ' p k i j) := hConn.mono fun p hp => congrFun (congrFun (congrFun hp k) i) j
    have hΓ := (coordinateChristoffel_contDiffAt hg hG k i j).differentiableAt (by norm_num)
    have hDeriv := coordinatePartial_diagonalAffine (fun p => coordinateChristoffel g p k i j) b d x l
      (d i * d j * (d k)⁻¹) hΓ
    unfold connectionCoordinateDerivative coordinatePartial at *
    rw [hEq.fderiv_eq (𝕜 := ℝ)]
    exact hDeriv
  have hRic (i j : I) : ricciFromConnection (coordinateChristoffel (diagonalAffineCoordinateMetric g b d) x)
      (connectionCoordinateDerivative (coordinateChristoffel (diagonalAffineCoordinateMetric g b d)) x) i j =
      d i * d j * ricciFromConnection (coordinateChristoffel g y)
        (connectionCoordinateDerivative (coordinateChristoffel g) y) i j := by
    have hD' : connectionCoordinateDerivative (coordinateChristoffel (diagonalAffineCoordinateMetric g b d)) x =
        fun l k i j => d i * d j * (d k)⁻¹ * d l * connectionCoordinateDerivative (coordinateChristoffel g) y l k i j := by
      funext l k i j
      exact hD l k i j
    rw [hConn.self_of_nhds, hD']
    exact diagonalAffineRicci d hd _ _ i j
  simp only [coordinateScalarCurvature, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    diagonalAffineCoordinateMetric_inverse g b d x hd hG, hRic]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd i, hd j]
  ring

end

end Uniruledness.AbelianCover
