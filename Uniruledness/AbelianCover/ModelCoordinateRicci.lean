import Uniruledness.AbelianCover.ModelChristoffelConnection
import Uniruledness.AbelianCover.ProductCoordinateDerivatives

/-!
# Ricci contraction of the actual model tangent connection
-/

namespace Uniruledness.AbelianCover

open Bundle
open scoped BigOperators Manifold

noncomputable section

private abbrev Model (J : Type*) := J → ℝ

variable {J : Type*} [Fintype J] [DecidableEq J]

private def coordinateField (i : J) : (x : Model J) → TangentSpace (𝓘(ℝ, Model J)) x :=
  fun _ => Pi.single i 1

private theorem coordinateField_bracket (i j : J) (x : Model J) :
    VectorField.mlieBracket (𝓘(ℝ, Model J)) (coordinateField i) (coordinateField j) x = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : Model J => Pi.single i 1)
    (fun _ => Pi.single j 1) Set.univ x = 0
  simp [VectorField.lieBracketWithin, fderivWithin_univ]

private theorem modelConnectionBilinear_single_left (Γ : Model J → J → J → J → ℝ)
    (x v : Model J) (i k : J) :
    modelConnectionBilinear Γ x (Pi.single i 1) v k = ∑ j, v j * Γ x k i j := by
  simp [modelConnectionBilinear_apply, Pi.single_apply, ite_mul]

private theorem coordinatePartial_of_component {F : Model J → Model J} {x : Model J}
    (hF : DifferentiableAt ℝ F x) (i k : J) :
    (fderiv ℝ F x (Pi.single i 1)) k = coordinatePartial (fun y => F y k) x i := by
  let L : Model J →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have h := L.hasFDerivAt.comp x hF.hasFDerivAt
  change HasFDerivAt (fun y => F y k) (L.comp (fderiv ℝ F x)) x at h
  rw [coordinatePartial, h.fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The commutator of the covariant derivative in the coordinate
frame gives the usual components of the curvature tensor. -/
theorem modelCurvature_onCoordinateFrame (Γ : Model J → J → J → J → ℝ)
    (x : Model J) (hΓ : ∀ i j, DifferentiableAt ℝ (fun y k => Γ y k i j) x)
    (a b c k : J) :
    covariantCurvature (𝓘(ℝ, Model J)) (modelCovariantDerivative Γ)
        (coordinateField a) (coordinateField b) (coordinateField c) x k =
      connectionCoordinateDerivative Γ x a k b c - connectionCoordinateDerivative Γ x b k a c +
        (∑ j, (Γ x j b c * Γ x k a j - Γ x j a c * Γ x k b j)) := by
  have hDir (i j : J) :
      covariantInDirection (𝓘(ℝ, Model J)) (modelCovariantDerivative Γ) (coordinateField i)
        (coordinateField j) = fun y k => Γ y k i j := by
    funext y
    exact modelCovariantDerivative_single Γ y i j
  simp only [covariantCurvature, hDir, coordinateField_bracket, map_zero, sub_zero,
    modelCovariantDerivative_apply]
  change (fderiv ℝ (fun y l => Γ y l b c) x (Pi.single a 1)) k +
      modelConnectionBilinear Γ x (Pi.single a 1) (fun l => Γ x l b c) k -
    ((fderiv ℝ (fun y l => Γ y l a c) x (Pi.single b 1)) k +
      modelConnectionBilinear Γ x (Pi.single b 1) (fun l => Γ x l a c) k) = _
  rw [coordinatePartial_of_component (hΓ b c) a k, coordinatePartial_of_component (hΓ a c) b k,
    modelConnectionBilinear_single_left, modelConnectionBilinear_single_left, Finset.sum_sub_distrib]
  unfold connectionCoordinateDerivative
  abel

/-- A torsion-free tangent connection satisfies the first Bianchi
identity on coordinate vector fields. -/
theorem modelCurvature_coordinate_bianchi (Γ : Model J → J → J → J → ℝ)
    (hSymm : ∀ x k i j, Γ x k i j = Γ x k j i) (x : Model J)
    (hΓ : ∀ i j, DifferentiableAt ℝ (fun y k => Γ y k i j) x)
    (a b c k : J) :
    covariantCurvature (𝓘(ℝ, Model J)) (modelCovariantDerivative Γ)
        (coordinateField a) (coordinateField b) (coordinateField c) x k +
      covariantCurvature (𝓘(ℝ, Model J)) (modelCovariantDerivative Γ)
        (coordinateField b) (coordinateField c) (coordinateField a) x k +
      covariantCurvature (𝓘(ℝ, Model J)) (modelCovariantDerivative Γ)
        (coordinateField c) (coordinateField a) (coordinateField b) x k = 0 := by
  let d (i j l : J) := connectionCoordinateDerivative Γ x i k j l
  let p (i j l : J) := ∑ s, (Γ x s j l * Γ x k i s - Γ x s i l * Γ x k j s)
  have hD (i j l : J) : d i j l = d i l j := by
    have h : (fun y => Γ y k j l) = (fun y => Γ y k l j) := funext (fun y => hSymm y k j l)
    unfold d connectionCoordinateDerivative
    rw [h]
  have hDerivatives : d a b c - d b a c + (d b c a - d c b a) +
      (d c a b - d a c b) = 0 := by
    rw [hD b c a, hD c a b, hD a c b]
    abel
  have hProducts : p a b c + p b c a + p c a b = 0 := by
    simp only [p, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro s _
    rw [hSymm x s c a, hSymm x s a b, hSymm x s c b]
    abel
  simp only [modelCurvature_onCoordinateFrame Γ x hΓ]
  change d a b c - d b a c + p a b c + (d b c a - d c b a + p b c a) +
    (d c a b - d a c b + p c a b) = 0
  calc
    _ = (d a b c - d b a c + (d b c a - d c b a) + (d c a b - d a c b)) +
        (p a b c + p b c a + p c a b) := by abel
    _ = _ := by rw [hDerivatives, hProducts, add_zero]

/-- Contract the first input and the output of the actual model
curvature along coordinate vectors. -/
def modelCoordinateRicci (Γ : Model J → J → J → J → ℝ) (x : Model J) : Matrix J J ℝ :=
  fun i j => ∑ k, covariantCurvature (𝓘(ℝ, Model J)) (modelCovariantDerivative Γ)
    (coordinateField k) (coordinateField j) (coordinateField i) x k

/-- The coordinate Ricci formula computes the contraction of the
tangent connection whenever the lower indices are symmetric. -/
theorem modelCoordinateRicci_eq (Γ : Model J → J → J → J → ℝ)
    (hSymm : ∀ x k i j, Γ x k i j = Γ x k j i) (x : Model J)
    (hΓ : ∀ i j, DifferentiableAt ℝ (fun y k => Γ y k i j) x) :
    modelCoordinateRicci Γ x = ricciFromConnection (Γ x) (connectionCoordinateDerivative Γ x) := by
  have hDSymm (a k i j : J) : connectionCoordinateDerivative Γ x a k i j =
      connectionCoordinateDerivative Γ x a k j i := by
    have h : (fun y => Γ y k i j) = (fun y => Γ y k j i) := funext (fun y => hSymm y k i j)
    unfold connectionCoordinateDerivative
    rw [h]
  ext i j
  unfold modelCoordinateRicci ricciFromConnection
  apply Finset.sum_congr rfl
  intro k _
  rw [modelCurvature_onCoordinateFrame Γ x hΓ, hDSymm k k j i, hDSymm j k k i]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hSymm x l j i, hSymm x l k i]
  ring

end

end Uniruledness.AbelianCover
