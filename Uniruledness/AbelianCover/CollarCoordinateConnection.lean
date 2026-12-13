import Uniruledness.AbelianCover.CollarRicciCoordinates
import Uniruledness.AbelianCover.ParametricCoordinateScalarCurvature

/-!
# The connection of a metric with a unit radial coordinate
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Radial := PUnit.{1}
private abbrev Indices := Radial ⊕ I
private abbrev V := I → ℝ
private abbrev normalIndex : Indices (I := I) := .inl PUnit.unit

/-- Split a collar coordinate into its radial coordinate and its
coordinates along a slice. -/
def collarCoordinateComponents : (Indices (I := I) → ℝ) →L[ℝ] ℝ × V (I := I) :=
  (ContinuousLinearMap.proj normalIndex).prod secondCoordinateProjection

/-- The metric `ds² + h(s)` in a coordinate collar. -/
def collarCoordinateMetric (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ) : Matrix (Indices (I := I)) (Indices (I := I)) ℝ :=
  let p := collarCoordinateComponents z
  Matrix.fromBlocks (1 : Matrix Radial Radial ℝ) 0 0 (h p.1 p.2)

omit [Fintype I] in
private theorem collarCoordinateComponents_single_normal :
    collarCoordinateComponents (I := I) (Pi.single normalIndex 1) = (1, 0) := by
  ext
  · simp [collarCoordinateComponents]
  · simp [collarCoordinateComponents, secondCoordinateProjection]

omit [Fintype I] in
private theorem collarCoordinateComponents_single_tangent (k : I) :
    collarCoordinateComponents (Pi.single (.inr k) 1) = (0, Pi.single k 1) := by
  ext
  · simp [collarCoordinateComponents]
  · simp [collarCoordinateComponents, secondCoordinateProjection, Pi.single_apply]

private theorem collarCoordinatePartial_fderiv (f : ℝ → V (I := I) → ℝ)
    (z : Indices (I := I) → ℝ) (k : Indices (I := I))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (collarCoordinateComponents z)) :
    coordinatePartial (Function.uncurry f ∘ collarCoordinateComponents) z k =
      fderiv ℝ (Function.uncurry f) (collarCoordinateComponents z)
        (collarCoordinateComponents (Pi.single k 1)) := by
  unfold coordinatePartial
  rw [(hf.hasFDerivAt.comp z collarCoordinateComponents.hasFDerivAt).fderiv]
  rfl

omit [DecidableEq I] in
private theorem collarFamily_radialDerivative_eq (f : ℝ → V (I := I) → ℝ) (p : ℝ × V (I := I))
    (hf : DifferentiableAt ℝ (Function.uncurry f) p) :
    deriv (fun t => f t p.2) p.1 = fderiv ℝ (Function.uncurry f) p (1, 0) := by
  let L := ContinuousLinearMap.inl ℝ ℝ (V (I := I))
  have hLine : HasFDerivAt (fun t : ℝ => (t, p.2)) L p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h := (hf.hasFDerivAt.comp p.1 hLine).fderiv
  change fderiv ℝ (fun t => f t p.2) p.1 = _ at h
  change fderiv ℝ (fun t => f t p.2) p.1 1 = _
  rw [h]
  rfl

theorem collarCoordinatePartial_normal (f : ℝ → V (I := I) → ℝ)
    (z : Indices (I := I) → ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (collarCoordinateComponents z)) :
    coordinatePartial (Function.uncurry f ∘ collarCoordinateComponents) z normalIndex =
      deriv (fun t => f t (collarCoordinateComponents z).2) (collarCoordinateComponents z).1 := by
  rw [collarCoordinatePartial_fderiv _ _ _ hf, collarCoordinateComponents_single_normal]
  exact (collarFamily_radialDerivative_eq f _ hf).symm

theorem collarCoordinatePartial_tangent (f : ℝ → V (I := I) → ℝ)
    (z : Indices (I := I) → ℝ) (k : I)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (collarCoordinateComponents z)) :
    coordinatePartial (Function.uncurry f ∘ collarCoordinateComponents) z (.inr k) =
      coordinatePartial (f (collarCoordinateComponents z).1) (collarCoordinateComponents z).2 k := by
  let p := collarCoordinateComponents z
  let L := ContinuousLinearMap.inr ℝ ℝ (V (I := I))
  have hSlice : HasFDerivAt (fun y : V (I := I) => (p.1, y)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h := (hf.hasFDerivAt.comp p.2 hSlice).fderiv
  change fderiv ℝ (f p.1) p.2 = _ at h
  rw [collarCoordinatePartial_fderiv _ _ _ hf, collarCoordinateComponents_single_tangent,
    coordinatePartial, h]
  rfl

omit [DecidableEq I] in
/-- The radial derivative of a jointly twice differentiable family
is jointly continuously differentiable. -/
theorem collarFamily_radialDerivative_contDiffAt (f : ℝ → V (I := I) → ℝ) (p : ℝ × V (I := I))
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    ContDiffAt ℝ 1 (fun z => deriv (fun t => f t z.2) z.1) p := by
  have h₂ : ContDiffAt ℝ (1 + 1) (Function.uncurry f) p := by
    have hn : (1 + 1 : ℕ∞ω) = 2 := by norm_num
    rwa [hn]
  have hD : ContDiffAt ℝ 1 (fun z => fderiv ℝ (Function.uncurry f) z (1, 0)) p :=
    h₂.fderiv_right_succ.clm_apply contDiffAt_const
  exact hD.congr_of_eventuallyEq ((hf.eventually (by norm_num)).mono fun z hz =>
    collarFamily_radialDerivative_eq f z (hz.differentiableAt (by norm_num)))

/-- The derivative of the slice metric with respect to the radial coordinate. -/
def collarSliceMetricDerivative (h : ℝ → V (I := I) → Matrix I I ℝ) (t : ℝ) (x : V (I := I)) : Matrix I I ℝ :=
  Matrix.of fun i j => deriv (fun s => h s x i j) t

theorem collarSliceMetricDerivative_contDiffAt (h : ℝ → V (I := I) → Matrix I I ℝ)
    (p : ℝ × V (I := I)) (i j : I)
    (hh : ContDiffAt ℝ 2 (fun z : ℝ × V (I := I) => h z.1 z.2 i j) p) :
    ContDiffAt ℝ 1 (fun z => collarSliceMetricDerivative h z.1 z.2 i j) p :=
  collarFamily_radialDerivative_contDiffAt (fun t x => h t x i j) p hh

/-- The mixed connection coefficients of a collar are the shape operator. -/
def collarShapeOperator (h : ℝ → V (I := I) → Matrix I I ℝ) (t : ℝ) (x : V (I := I)) : Matrix I I ℝ :=
  (1 / 2 : ℝ) • ((h t x)⁻¹ * collarSliceMetricDerivative h t x)

/-- The normal connection coefficients of two vectors tangent to a slice. -/
def collarNormalConnection (h : ℝ → V (I := I) → Matrix I I ℝ) (t : ℝ) (x : V (I := I)) : Matrix I I ℝ :=
  -(1 / 2 : ℝ) • collarSliceMetricDerivative h t x

theorem collarNormalConnection_shape_relation (h : ℝ → V (I := I) → Matrix I I ℝ) (t : ℝ) (x : V (I := I)) :
    (h t x)⁻¹ * collarNormalConnection h t x = -collarShapeOperator h t x := by
  rw [collarNormalConnection, collarShapeOperator, Matrix.mul_smul, neg_smul]

theorem collarShapeOperator_contDiffAt (h : ℝ → V (I := I) → Matrix I I ℝ) (p : ℝ × V (I := I))
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun z : ℝ × V (I := I) => h z.1 z.2 i j) p)
    (hDet : IsUnit (h p.1 p.2).det) (i j : I) :
    ContDiffAt ℝ 1 (fun z => collarShapeOperator h z.1 z.2 i j) p := by
  simp only [collarShapeOperator, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro k _
  exact (coordinateMatrixInverse_contDiffAt (n := 1) (fun a b => (hh a b).of_le (by norm_num)) hDet i k).mul
    (collarSliceMetricDerivative_contDiffAt h p k j (hh k j))

theorem collarNormalConnection_contDiffAt (h : ℝ → V (I := I) → Matrix I I ℝ) (p : ℝ × V (I := I))
    (i j : I) (hh : ContDiffAt ℝ 2 (fun z : ℝ × V (I := I) => h z.1 z.2 i j) p) :
    ContDiffAt ℝ 1 (fun z => collarNormalConnection h z.1 z.2 i j) p := by
  simp only [collarNormalConnection, Matrix.smul_apply, smul_eq_mul]
  exact contDiffAt_const.mul (collarSliceMetricDerivative_contDiffAt h p i j hh)

private theorem collarMetricDerivative_normal (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ) (i j : I)
    (hh : DifferentiableAt ℝ (fun p : ℝ × V (I := I) => h p.1 p.2 i j) (collarCoordinateComponents z)) :
    metricCoordinateDerivative (collarCoordinateMetric h) z normalIndex (.inr i) (.inr j) =
      collarSliceMetricDerivative h (collarCoordinateComponents z).1 (collarCoordinateComponents z).2 i j :=
  collarCoordinatePartial_normal (fun t x => h t x i j) z hh

private theorem collarMetricDerivative_tangent (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ) (k i j : I)
    (hh : DifferentiableAt ℝ (fun p : ℝ × V (I := I) => h p.1 p.2 i j) (collarCoordinateComponents z)) :
    metricCoordinateDerivative (collarCoordinateMetric h) z (.inr k) (.inr i) (.inr j) =
      metricCoordinateDerivative (h (collarCoordinateComponents z).1) (collarCoordinateComponents z).2 k i j :=
  collarCoordinatePartial_tangent (fun t x => h t x i j) z k hh

omit [Fintype I] in
private theorem collarMetricDerivative_left (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ) (k j : Indices (I := I)) :
    metricCoordinateDerivative (collarCoordinateMetric h) z k normalIndex j = 0 := by
  cases j <;> simp [metricCoordinateDerivative, coordinatePartial, collarCoordinateMetric]

omit [Fintype I] in
private theorem collarMetricDerivative_right (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ) (k i : Indices (I := I)) :
    metricCoordinateDerivative (collarCoordinateMetric h) z k i normalIndex = 0 := by
  cases i <;> simp [metricCoordinateDerivative, coordinatePartial, collarCoordinateMetric]

set_option maxHeartbeats 1800000 in
/-- The actual Christoffel symbols of the collar have the block pattern
determined by the slice connection and its shape operator. -/
theorem coordinateChristoffel_collar (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ)
    (hSymm : ∀ t x i j, h t x i j = h t x j i)
    (hh : ∀ i j, DifferentiableAt ℝ (fun p : ℝ × V (I := I) => h p.1 p.2 i j)
      (collarCoordinateComponents z))
    (hDet : IsUnit (h (collarCoordinateComponents z).1 (collarCoordinateComponents z).2).det) :
    let p := collarCoordinateComponents z
    coordinateChristoffel (collarCoordinateMetric h) z = collarConnectionCoefficients
      (coordinateChristoffel (h p.1) p.2) (collarShapeOperator h p.1 p.2) (collarNormalConnection h p.1 p.2) := by
  let p := collarCoordinateComponents z
  have hInv : (collarCoordinateMetric h z)⁻¹ = fromBlocks (1 : Matrix Radial Radial ℝ) 0 0 (h p.1 p.2)⁻¹ := by
    unfold collarCoordinateMetric
    rw [productMetric_inverse _ _ (by simp) hDet, inv_one]
  have hD (i j : I) : collarSliceMetricDerivative h p.1 p.2 i j = collarSliceMetricDerivative h p.1 p.2 j i := by
    simp only [collarSliceMetricDerivative, Matrix.of_apply]
    rw [show (fun s => h s p.2 i j) = (fun s => h s p.2 j i) from funext fun s => hSymm s p.2 i j]
  funext k i j
  rcases k with ⟨⟨⟩⟩ | k <;> rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;>
    simp [coordinateChristoffel, hInv, Fintype.sum_sum_type,
      collarConnectionCoefficients, collarMetricDerivative_left, collarMetricDerivative_right,
      collarMetricDerivative_normal h z _ _ (hh _ _), collarMetricDerivative_tangent h z _ _ _ (hh _ _),
      collarShapeOperator, collarNormalConnection, Matrix.mul_apply, p]
  all_goals
    apply Finset.sum_congr rfl
    intro l _
    rw [hD]

end

end Uniruledness.AbelianCover
