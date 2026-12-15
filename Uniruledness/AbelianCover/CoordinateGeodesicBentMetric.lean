import Uniruledness.AbelianCover.CoordinateGeodesicThinBend
import Uniruledness.AbelianCover.PositiveScalarCurvatureChartGluing
import Uniruledness.AbelianCover.PositiveSliceCollarStretching
import Uniruledness.AbelianCover.BlockPositiveDefinite

/-! Positive definite geodesic bends and exact matching at their ends. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M J : Type*} [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Collar (J : Type*) := V (PUnit.{1} ⊕ J)

omit [DecidableEq M] in
/-- A nonsingular pullback of a positive definite metric is positive definite. -/
theorem coordinateMetricPullback_posDef_of_isUnit_det (g : V M → Matrix M M ℝ) (f : V J → V M) (x : V J)
    (hg : (g (f x)).PosDef) (hDet : IsUnit (coordinateMetricPullback g f x).det) :
    (coordinateMetricPullback g f x).PosDef := by
  have h := hg.posSemidef.conjTranspose_mul_mul_same (coordinateJacobianMatrix f x)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hDet)

omit [DecidableEq M] in
theorem coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback
    (g : V M → Matrix M M ℝ) (Ψ : ℝ × V J → V M × V M) (r : ℝ) (x : V J)
    (hΨ : DifferentiableAt ℝ Ψ (r, x)) :
    coordinateGeodesicSlicePullbackMetric g Ψ r x =
      coordinateMetricPullback g (fun y => (Ψ (r, y)).1) x := by
  let L := ContinuousLinearMap.inr ℝ ℝ (V J)
  have hL : HasFDerivAt (fun y : V J => (r, y)) L x :=
    (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
  have hD : fderiv ℝ (fun y => (Ψ (r, y)).1) x =
      (fderiv ℝ (fun q => (Ψ q).1) (r, x)).comp L :=
    (hΨ.fst.hasFDerivAt.comp x hL).fderiv
  ext i j
  rw [coordinateMetricPullback_apply, hD]
  rfl

omit [DecidableEq M] in
/-- The slice coefficients of a smooth geodesic variation are jointly smooth. -/
theorem coordinateGeodesicSlicePullbackMetric_contDiffAt (g : V M → Matrix M M ℝ)
    (Ψ : ℝ × V J → V M × V M) (p : ℝ × V J)
    (hΨ : ContDiffAt ℝ ∞ Ψ p) (hg : ∀ a b, ContDiffAt ℝ ∞ (fun y => g y a b) (Ψ p).1) (i j : J) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V J => coordinateGeodesicSlicePullbackMetric g Ψ q.1 q.2 i j) p := by
  let T (k : J) (q : ℝ × V J) := fderiv ℝ (fun w => (Ψ w).1) q (0, Pi.single k 1)
  have hT (k : J) : ContDiffAt ℝ ∞ (T k) p :=
    (hΨ.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hV (k : J) (a : M) := (contDiff_apply ℝ (fun _ : M => ℝ) a).contDiffAt.comp p (hT k)
  have hG (a b : M) := (hg a b).comp p hΨ.fst
  change ContDiffAt ℝ ∞ (fun q => T i q ⬝ᵥ (g (Ψ q).1 *ᵥ T j q)) p
  simp only [dotProduct, Matrix.mulVec]
  exact ContDiffAt.sum fun a _ => (hV i a).mul (ContDiffAt.sum fun b _ => (hG a b).mul (hV j b))

/-- A bent collar at a nonsingular positively curved slice is a smooth
positive definite metric with positive scalar curvature. -/
theorem coordinateGeodesicBentCollar_positiveSmoothAt (g : V M → Matrix M M ℝ)
    (Ψ : ℝ × V J → V M × V M) (r : ℝ → ℝ) (s : ℝ) (x : V J)
    (hr : ContDiffAt ℝ ∞ r s) (hΨ : ContDiffAt ℝ ∞ Ψ (r s, x))
    (hg : ∀ a b, ContDiffAt ℝ ∞ (fun y => g y a b) (Ψ (r s, x)).1)
    (hG : (g (Ψ (r s, x)).1).PosDef)
    (hDet : IsUnit (coordinateGeodesicSlicePullbackMetric g Ψ (r s) x).det)
    (hScalar : let h := collarCoordinateMetric (fun t => coordinateGeodesicSlicePullbackMetric g Ψ (r t))
      0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s x)) :
    positiveSmoothCoordinateMetricAt
      (collarCoordinateMetric (fun t => coordinateGeodesicSlicePullbackMetric g Ψ (r t))) (collarCoordinatePoint s x) := by
  have hPD : (coordinateGeodesicSlicePullbackMetric g Ψ (r s) x).PosDef := by
    have hEq := coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback g Ψ (r s) x
      (hΨ.differentiableAt (by simp))
    rw [hEq]
    exact coordinateMetricPullback_posDef_of_isUnit_det g _ x hG (hEq ▸ hDet)
  have hSlice (i j : J) : ContDiffAt ℝ ∞
      (fun p : ℝ × V J => coordinateGeodesicSlicePullbackMetric g Ψ (r p.1) p.2 i j) (s, x) := by
    have hParam : ContDiffAt ℝ ∞ (fun p : ℝ × V J => (r p.1, p.2)) (s, x) :=
      (hr.comp (s, x) contDiffAt_fst).prodMk contDiffAt_snd
    have h := (coordinateGeodesicSlicePullbackMetric_contDiffAt g Ψ (r s, x) hΨ hg i j).comp (s, x) hParam
    exact h
  refine ⟨?_, ?_, hScalar⟩
  · simpa only [collarCoordinateMetric, collarCoordinateComponents_point] using fromBlocks_zero_posDef Matrix.PosDef.one hPD
  · exact fun i j => collarCoordinateMetric_contDiffAt _ _ _
      (fun a b => by simpa only [collarCoordinateComponents_point] using hSlice a b) i j

/-- Translate only the radial coordinate of a collar point. -/
def coordinateCollarRadialShift (d : ℝ) (z : Collar J) : Collar J :=
  let p := collarCoordinateComponents z
  collarCoordinatePoint (p.1 + d) p.2

omit [Fintype J] [DecidableEq J] in
@[simp] theorem coordinateCollarRadialShift_point (d t : ℝ) (x : V J) :
    coordinateCollarRadialShift d (collarCoordinatePoint t x) = collarCoordinatePoint (t + d) x := rfl

omit [Fintype J] [DecidableEq J] in
private theorem coordinateCollarRadialShift_eq_add (d : ℝ) (z : Collar J) :
    coordinateCollarRadialShift d z = z + collarCoordinatePoint d 0 := by
  funext i
  cases i with
  | inl k => cases k; rfl
  | inr k => change z (.inr k) = z (.inr k) + 0; rw [add_zero]

/-- The radial translation has the identity Jacobian. -/
theorem coordinateMetricPullback_radialShift (g : Collar J → Matrix (PUnit.{1} ⊕ J) (PUnit.{1} ⊕ J) ℝ)
    (d : ℝ) (z : Collar J) : coordinateMetricPullback g (coordinateCollarRadialShift d) z =
      g (coordinateCollarRadialShift d z) := by
  have hD : HasFDerivAt (coordinateCollarRadialShift d) (ContinuousLinearMap.id ℝ (Collar J)) z := by
    exact ((hasFDerivAt_id z).add_const (collarCoordinatePoint d 0)).congr_of_eventuallyEq
      (Eventually.of_forall (coordinateCollarRadialShift_eq_add d))
  have hA : coordinateJacobianMatrix (coordinateCollarRadialShift d) z = 1 := by
    unfold coordinateJacobianMatrix
    rw [hD.fderiv]
    exact LinearMap.toMatrix'_id
  simp only [coordinateMetricPullback, hA, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

omit [Fintype J] [DecidableEq J] in
/-- On the cylindrical interval of a bend, the metric agrees exactly with
the product metric on the slice of the inner radius. -/
theorem coordinateBentCollar_eq_cylinder (h : ℝ → V J → Matrix J J ℝ) (r : ℝ → ℝ)
    (s r₀ : ℝ) (z : V J) (hr : r s = r₀) :
    collarCoordinateMetric (fun t => h (r t)) (collarCoordinatePoint s z) =
      collarCoordinateMetric (fun _ => h r₀) (collarCoordinatePoint s z) := by
  simp only [collarCoordinateMetric, collarCoordinateComponents_point, hr]

/-- Where the bend has unit radial speed and offset `d`, its metric is the
original collar pulled back by radial translation. -/
theorem coordinateBentCollar_eq_radialShift (h : ℝ → V J → Matrix J J ℝ) (r : ℝ → ℝ)
    (s d : ℝ) (z : V J) (hr : r s = s + d) :
    collarCoordinateMetric (fun t => h (r t)) (collarCoordinatePoint s z) =
      coordinateMetricPullback (collarCoordinateMetric h) (coordinateCollarRadialShift d) (collarCoordinatePoint s z) := by
  rw [coordinateMetricPullback_radialShift, coordinateCollarRadialShift_point]
  simp only [collarCoordinateMetric, collarCoordinateComponents_point, hr]

end

end Uniruledness.AbelianCover
