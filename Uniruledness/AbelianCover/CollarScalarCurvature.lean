import Uniruledness.AbelianCover.CollarCoordinateConnection
import Uniruledness.AbelianCover.CoordinateMetricGerms

/-!
# Scalar curvature of an actual coordinate collar
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Radial := PUnit.{1}
private abbrev Indices := Radial ⊕ I
private abbrev V := I → ℝ
private abbrev normalIndex : Indices (I := I) := .inl PUnit.unit

private def collarConnectionField (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ) : Indices (I := I) → Indices (I := I) → Indices (I := I) → ℝ :=
  let p := collarCoordinateComponents z
  collarConnectionCoefficients (coordinateChristoffel (h p.1) p.2)
    (collarShapeOperator h p.1 p.2) (collarNormalConnection h p.1 p.2)

/-- The scalar curvature of `ds² + h(s)` is given by the slice Ricci
tensor, the shape matrices, and their radial derivatives. -/
theorem coordinateScalarCurvature_collar (h : ℝ → V (I := I) → Matrix I I ℝ)
    (z : Indices (I := I) → ℝ)
    (hSymm : ∀ t x i j, h t x i j = h t x j i)
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × V (I := I) => h p.1 p.2 i j) (collarCoordinateComponents z))
    (hDet : IsUnit (h (collarCoordinateComponents z).1 (collarCoordinateComponents z).2).det) :
    let p := collarCoordinateComponents z
    let A := coordinateChristoffel (h p.1)
    coordinateScalarCurvature (collarCoordinateMetric h) (coordinateChristoffel (collarCoordinateMetric h)) z =
      collarScalarCurvatureExpression (h p.1 p.2) (ricciFromConnection (A p.2) (connectionCoordinateDerivative A p.2))
        (collarShapeOperator h p.1 p.2) (collarNormalConnection h p.1 p.2)
        (Matrix.of fun i j => deriv (fun t => collarShapeOperator h t p.2 i j) p.1)
        (Matrix.of fun i j => deriv (fun t => collarNormalConnection h t p.2 i j) p.1) := by
  let p := collarCoordinateComponents z
  have hNear := (collarCoordinateComponents (I := I)).continuous.continuousAt.eventually
    (coordinateMatrix_eventually_nonsingular_differentiable hh hDet)
  have hΓ : coordinateChristoffel (collarCoordinateMetric h) =ᶠ[𝓝 z] collarConnectionField h :=
    hNear.mono fun y hy => coordinateChristoffel_collar h y hSymm hy.2 hy.1
  rw [coordinateScalarCurvature_congr (.of_forall fun _ => rfl) hΓ]
  let a (t : ℝ) (x : V (I := I)) := coordinateChristoffel (h t) x
  let S := collarShapeOperator h
  let T := collarNormalConnection h
  let da (l : Indices (I := I)) (k i j : I) := coordinatePartial
    (Function.uncurry (fun t x => a t x k i j) ∘ collarCoordinateComponents) z l
  let dS (l : Indices (I := I)) : Matrix I I ℝ := Matrix.of fun i j =>
    coordinatePartial (Function.uncurry (fun t x => S t x i j) ∘ collarCoordinateComponents) z l
  let dT (l : Indices (I := I)) : Matrix I I ℝ := Matrix.of fun i j =>
    coordinatePartial (Function.uncurry (fun t x => T t x i j) ∘ collarCoordinateComponents) z l
  have hD : connectionCoordinateDerivative (collarConnectionField h) z =
      fun l => collarConnectionCoefficients (da l) (dS l) (dT l) := by
    funext l k i j
    rcases k with k | k <;> rcases i with i | i <;> rcases j with j | j <;> first
      | rfl
      | simp [connectionCoordinateDerivative, collarConnectionField, collarConnectionCoefficients, coordinatePartial]
  rw [coordinateScalarCurvature, hD]
  change ((fromBlocks (1 : Matrix Radial Radial ℝ) 0 0 (h p.1 p.2))⁻¹ *
    ricciFromConnection (collarConnectionCoefficients (a p.1 p.2) (S p.1 p.2) (T p.1 p.2))
      (fun l => collarConnectionCoefficients (da l) (dS l) (dT l))).trace = _
  rw [collarScalarFromConnection _ hDet]
  have hA : (fun l => da (.inr l)) = connectionCoordinateDerivative (a p.1) p.2 := by
    funext l k i j
    exact collarCoordinatePartial_tangent (fun t x => a t x k i j) z l
      ((coordinateChristoffel_family_contDiffAt h p hh hDet k i j).differentiableAt (by simp))
  have hS : dS normalIndex = Matrix.of (fun i j => deriv (fun t => S t p.2 i j) p.1) := by
    ext i j
    exact collarCoordinatePartial_normal (fun t x => S t x i j) z
      ((collarShapeOperator_contDiffAt h p hh hDet i j).differentiableAt (by simp))
  have hT : dT normalIndex = Matrix.of (fun i j => deriv (fun t => T t p.2 i j) p.1) := by
    ext i j
    exact collarCoordinatePartial_normal (fun t x => T t x i j) z
      ((collarNormalConnection_contDiffAt h p i j (hh i j)).differentiableAt (by simp))
  rw [hA, hS, hT]

end

end Uniruledness.AbelianCover
