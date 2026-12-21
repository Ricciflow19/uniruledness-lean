import Uniruledness.AbelianCover.CoordinateRicciTrace
import Uniruledness.AbelianCover.ModelChristoffelConnection

/-!
# Matrix curvature and the tangent covariant curvature in a coordinate chart
-/

namespace Uniruledness.AbelianCover

open Bundle Matrix
open scoped BigOperators ContDiff Manifold

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev V := I → ℝ

private theorem modelConnectionBilinear_eq_connectionMatrix
    (Γ : V (I := I) → I → I → I → ℝ) (x u v : V (I := I)) :
    modelConnectionBilinear Γ x u v = coordinateConnectionMatrix (Γ x) u *ᵥ v := by
  funext k
  simp only [modelConnectionBilinear_apply, coordinateConnectionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem matrixDirectionalDerivative_mulVec_const
    (A : V (I := I) → Matrix I I ℝ) (x u w : V (I := I))
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    fderiv ℝ (fun y => A y *ᵥ w) x u = matrixDirectionalDerivative A x u *ᵥ w := by
  let D (i : I) : V (I := I) →L[ℝ] ℝ := ∑ j : I, w j • fderiv ℝ (fun y => A y i j) x
  have hRow (i : I) : HasFDerivAt (fun y => (A y *ᵥ w) i) (D i) x := by
    simpa only [Matrix.mulVec,dotProduct,D] using
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hA i j).hasFDerivAt.mul_const (w j))
  have hDeriv : HasFDerivAt (fun y => A y *ᵥ w) (ContinuousLinearMap.pi D) x :=
    hasFDerivAt_pi.mpr hRow
  rw [hDeriv.fderiv]
  ext i
  simp [D,ContinuousLinearMap.pi_apply,Matrix.mulVec,dotProduct,matrixDirectionalDerivative,mul_comm]

private def constantModelCoordinateField (u : V (I := I)) (x : V (I := I)) :
    TangentSpace (𝓘(ℝ,V (I := I))) x := u

private theorem constantModelFields_bracket (x u v : V (I := I)) :
    VectorField.mlieBracket (𝓘(ℝ,V (I := I))) (constantModelCoordinateField u) (constantModelCoordinateField v) x = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : V (I := I) => u) (fun _ => v) Set.univ x = 0
  simp [VectorField.lieBracketWithin, fderivWithin_univ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Christoffel curvature endomorphism is exactly the tangent
curvature of the model Levi–Civita derivative on constant coordinate
fields. -/
theorem coordinateCurvatureEndomorphism_eq_modelCovariantCurvature
    (g : V (I := I) → Matrix I I ℝ) (x u v w : V (I := I))
    (hΓ : ∀ a b c, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y a b c) x) :
    covariantCurvature (𝓘(ℝ,V (I := I))) (modelCovariantDerivative (coordinateChristoffel g))
      (fun _ => u) (fun _ => v) (fun _ => w) x = coordinateCurvatureEndomorphism g x u v *ᵥ w := by
  let Γ := coordinateChristoffel g
  let C (a : V (I := I)) (y : V (I := I)) := coordinateConnectionMatrix (Γ y) a
  have hD (a : V (I := I)) (i j : I) : DifferentiableAt ℝ (fun y => C a y i j) x :=
    (coordinateConnectionMatrix_family_contDiffAt Γ id (fun _ => a) x
      hΓ contDiffAt_id contDiffAt_const i j).differentiableAt one_ne_zero
  have hDir (a b : V (I := I)) : covariantInDirection (𝓘(ℝ,V (I := I)))
      (modelCovariantDerivative Γ) (constantModelCoordinateField a) (constantModelCoordinateField b) =
      fun y => C a y *ᵥ b := by
    funext y
    change modelCovariantDerivative Γ (fun _ : V (I := I) => b) y a = _
    rw [modelCovariantDerivative_apply,fderiv_fun_const]
    change ((0 : V (I := I) →L[ℝ] V (I := I)) a + modelConnectionBilinear Γ y a b : V (I := I)) = _
    rw [zero_apply,zero_add]
    exact modelConnectionBilinear_eq_connectionMatrix Γ y a b
  change covariantCurvature (𝓘(ℝ,V (I := I))) (modelCovariantDerivative Γ)
    (constantModelCoordinateField u) (constantModelCoordinateField v) (constantModelCoordinateField w) x = _
  simp only [covariantCurvature,hDir,constantModelFields_bracket,map_zero,sub_zero]
  change modelCovariantDerivative Γ (fun y => C v y *ᵥ w) x u -
    modelCovariantDerivative Γ (fun y => C u y *ᵥ w) x v = _
  rw [modelCovariantDerivative_apply,modelCovariantDerivative_apply]
  change (fderiv ℝ (fun y => C v y *ᵥ w) x u + modelConnectionBilinear Γ x u (C v x *ᵥ w)) -
    (fderiv ℝ (fun y => C u y *ᵥ w) x v + modelConnectionBilinear Γ x v (C u x *ᵥ w)) = _
  rw [matrixDirectionalDerivative_mulVec_const (C v) x u w (hD v),
    matrixDirectionalDerivative_mulVec_const (C u) x v w (hD u),
    modelConnectionBilinear_eq_connectionMatrix, modelConnectionBilinear_eq_connectionMatrix]
  change (matrixDirectionalDerivative (C v) x u *ᵥ w + C u x *ᵥ (C v x *ᵥ w)) -
    (matrixDirectionalDerivative (C u) x v *ᵥ w + C v x *ᵥ (C u x *ᵥ w)) = _
  unfold coordinateCurvatureEndomorphism
  change _ = (matrixDirectionalDerivative (C v) x u - matrixDirectionalDerivative (C u) x v +
    C u x * C v x - C v x * C u x) *ᵥ w
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

end

end Uniruledness.AbelianCover
