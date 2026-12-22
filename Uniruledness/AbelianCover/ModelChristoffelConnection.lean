import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Uniruledness.AbelianCover.CovariantCurvature

/-!
# A tangent covariant derivative with given coordinate coefficients
-/

namespace Uniruledness.AbelianCover

open Bundle
open scoped BigOperators ContDiff Manifold

noncomputable section

private abbrev Model (J : Type*) := J → ℝ

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The connection term on a coordinate vector space, as a continuous
bilinear map in the direction and the vector being differentiated. -/
def modelConnectionBilinear (Γ : Model J → J → J → J → ℝ) (x : Model J) :
    Model J →L[ℝ] Model J →L[ℝ] Model J :=
  ∑ i, ∑ j, (ContinuousLinearMap.proj i).smulRight
    ((ContinuousLinearMap.proj j).smulRight (fun k => Γ x k i j))

theorem modelConnectionBilinear_apply (Γ : Model J → J → J → J → ℝ) (x u v : Model J) (k : J) :
    modelConnectionBilinear Γ x u v k = ∑ i, ∑ j, u i * (v j * Γ x k i j) := by
  simp [modelConnectionBilinear, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, smul_eq_mul]

theorem modelConnectionBilinear_single (Γ : Model J → J → J → J → ℝ) (x : Model J) (i j : J) :
    modelConnectionBilinear Γ x (Pi.single i 1) (Pi.single j 1) = fun k => Γ x k i j := by
  funext k
  simp [modelConnectionBilinear_apply, Pi.single_apply, ite_mul, mul_ite]

private theorem differentiableAt_modelField
    {Z : (y : Model J) → TangentSpace (𝓘(ℝ, Model J)) y} {x : Model J}
    (hZ : MDifferentiableAt (𝓘(ℝ, Model J)) (𝓘(ℝ, Model J)).tangent
      (fun y => (⟨y, Z y⟩ : TangentBundle (𝓘(ℝ, Model J)) (Model J))) x) :
    DifferentiableAt ℝ Z x := by
  have h : MDifferentiableAt (𝓘(ℝ, Model J)) (𝓘(ℝ, Model J)) (fun y => (Z y : Model J)) x := by
    simpa only [trivializationAt_model_space_apply] using
      (mdifferentiableAt_section (IB := 𝓘(ℝ, Model J)) (F := Model J)
        (E := TangentSpace (M := Model J) (𝓘(ℝ, Model J))) Z).mp hZ
  exact mdifferentiableAt_iff_differentiableAt.mp h

set_option backward.isDefEq.respectTransparency false in
/-- On the model vector space, the ordinary derivative plus a given
bilinear connection term is a covariant derivative on the tangent bundle. -/
def modelCovariantDerivative (Γ : Model J → J → J → J → ℝ) :
    CovariantDerivative (𝓘(ℝ, Model J)) (Model J) (TangentSpace (M := Model J) (𝓘(ℝ, Model J))) where
  toFun Z x := fderiv ℝ Z x + (modelConnectionBilinear Γ x).flip (Z x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro Z W x hZ hW _
      have hz := differentiableAt_modelField hZ
      have hw := differentiableAt_modelField hW
      change fderiv ℝ (Z + W) x + (modelConnectionBilinear Γ x).flip ((Z + W) x) =
        (fderiv ℝ Z x + (modelConnectionBilinear Γ x).flip (Z x)) +
          (fderiv ℝ W x + (modelConnectionBilinear Γ x).flip (W x))
      rw [fderiv_add hz hw, show (Z + W) x = Z x + W x from rfl, map_add]
      abel
    · intro Z g x hZ hg _
      have hz := differentiableAt_modelField hZ
      have hg' := mdifferentiableAt_iff_differentiableAt.mp hg
      have hDeriv : (show Model J →L[ℝ] ℝ from mfderiv (𝓘(ℝ, Model J)) 𝓘(ℝ, ℝ) g x) =
          fderiv ℝ g x := by
        rw [mfderiv_eq_fderiv]
        ext u
        rfl
      change fderiv ℝ (g • Z) x + (modelConnectionBilinear Γ x).flip ((g • Z) x) =
        g x • (fderiv ℝ Z x + (modelConnectionBilinear Γ x).flip (Z x)) +
          (show Model J →L[ℝ] ℝ from mfderiv (𝓘(ℝ, Model J)) 𝓘(ℝ, ℝ) g x).smulRight
            (show Model J from Z x)
      rw [fderiv_smul hg' hz, hDeriv, show (g • Z) x = g x • Z x from rfl,
        map_smul, smul_add]
      abel <;> rfl

theorem modelCovariantDerivative_apply (Γ : Model J → J → J → J → ℝ)
    (Z : Model J → Model J) (x u : Model J) :
    modelCovariantDerivative Γ Z x u = fderiv ℝ Z x u + modelConnectionBilinear Γ x u (Z x) :=
  rfl

/-- In the coordinate frame, the chosen coefficients are exactly the
coefficients of the covariant derivative. -/
theorem modelCovariantDerivative_single (Γ : Model J → J → J → J → ℝ)
    (x : Model J) (i j : J) :
    modelCovariantDerivative Γ (fun _ => Pi.single j 1) x (Pi.single i 1) = fun k => Γ x k i j := by
  simp only [modelCovariantDerivative_apply, fderiv_fun_const, Pi.zero_apply, zero_apply,
    zero_add, modelConnectionBilinear_single] <;> rfl

end

end Uniruledness.AbelianCover
