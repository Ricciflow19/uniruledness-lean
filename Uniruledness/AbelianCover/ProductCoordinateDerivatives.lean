import Mathlib.Analysis.Calculus.FDeriv.Pi
import Uniruledness.AbelianCover.ProductRicciCoordinates

/-!
# Derivatives of connection coefficients in product coordinates
-/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private abbrev E (I : Type*) := I → ℝ

/-- Differentiate a coefficient in the direction of a coordinate
vector. -/
def coordinatePartial (f : E I → ℝ) (x : E I) (i : I) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Restrict a product coordinate vector to the first factor. -/
def firstCoordinateProjection : E (I ⊕ J) →L[ℝ] E I :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

/-- Restrict a product coordinate vector to the second factor. -/
def secondCoordinateProjection : E (I ⊕ J) →L[ℝ] E J :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j)

private theorem partial_comp_clm {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (p : E A →L[ℝ] E B) (f : E B → ℝ) (x : E A) (k : A)
    (hf : DifferentiableAt ℝ f (p x)) :
    coordinatePartial (f ∘ p) x k = fderiv ℝ f (p x) (p (Pi.single k 1)) := by
  unfold coordinatePartial
  rw [(hf.hasFDerivAt.comp x p.hasFDerivAt).fderiv]
  rfl

private theorem firstCoordinateProjection_single (k : I) :
    (firstCoordinateProjection : E (I ⊕ J) →L[ℝ] E I) (Pi.single (Sum.inl k) 1) =
      Pi.single k 1 := by
  ext i
  simp [firstCoordinateProjection, Pi.single_apply]

private theorem firstCoordinateProjection_single_right (k : J) :
    (firstCoordinateProjection : E (I ⊕ J) →L[ℝ] E I) (Pi.single (Sum.inr k) 1) = 0 := by
  ext i
  simp [firstCoordinateProjection, Pi.single_apply]

private theorem secondCoordinateProjection_single (k : J) :
    (secondCoordinateProjection : E (I ⊕ J) →L[ℝ] E J) (Pi.single (Sum.inr k) 1) =
      Pi.single k 1 := by
  ext i
  simp [secondCoordinateProjection, Pi.single_apply]

private theorem secondCoordinateProjection_single_left (k : I) :
    (secondCoordinateProjection : E (I ⊕ J) →L[ℝ] E J) (Pi.single (Sum.inl k) 1) = 0 := by
  ext i
  simp [secondCoordinateProjection, Pi.single_apply]

private theorem coordinatePartial_first_left (f : E I → ℝ) (x : E (I ⊕ J)) (k : I)
    (hf : DifferentiableAt ℝ f (firstCoordinateProjection x)) :
    coordinatePartial (f ∘ firstCoordinateProjection) x (Sum.inl k) =
      coordinatePartial f (firstCoordinateProjection x) k := by
  rw [partial_comp_clm _ _ _ _ hf, firstCoordinateProjection_single]
  rfl

private theorem coordinatePartial_first_right (f : E I → ℝ) (x : E (I ⊕ J)) (k : J)
    (hf : DifferentiableAt ℝ f (firstCoordinateProjection x)) :
    coordinatePartial (f ∘ firstCoordinateProjection) x (Sum.inr k) = 0 := by
  rw [partial_comp_clm _ _ _ _ hf, firstCoordinateProjection_single_right, map_zero]

private theorem coordinatePartial_second_right (f : E J → ℝ) (x : E (I ⊕ J)) (k : J)
    (hf : DifferentiableAt ℝ f (secondCoordinateProjection x)) :
    coordinatePartial (f ∘ secondCoordinateProjection) x (Sum.inr k) =
      coordinatePartial f (secondCoordinateProjection x) k := by
  rw [partial_comp_clm _ _ _ _ hf, secondCoordinateProjection_single]
  rfl

private theorem coordinatePartial_second_left (f : E J → ℝ) (x : E (I ⊕ J)) (k : I)
    (hf : DifferentiableAt ℝ f (secondCoordinateProjection x)) :
    coordinatePartial (f ∘ secondCoordinateProjection) x (Sum.inl k) = 0 := by
  rw [partial_comp_clm _ _ _ _ hf, secondCoordinateProjection_single_left, map_zero]

/-- The product of connection coefficient fields evaluated at the
corresponding factor coordinates. -/
def productConnectionField (a : E I → I → I → I → ℝ) (b : E J → J → J → J → ℝ)
    (x : E (I ⊕ J)) : I ⊕ J → I ⊕ J → I ⊕ J → ℝ :=
  productConnectionCoefficients (a (firstCoordinateProjection x)) (b (secondCoordinateProjection x))

/-- Actual coordinate derivatives of the coefficient fields. -/
def connectionCoordinateDerivative (a : E I → I → I → I → ℝ) (x : E I) :
    I → I → I → I → ℝ :=
  fun l k i j => coordinatePartial (fun y => a y k i j) x l

set_option maxHeartbeats 12000000 in
/-- Derivatives along the other factor vanish, and the derivatives
along each factor agree with its own derivatives. -/
theorem connectionCoordinateDerivative_product
    (a : E I → I → I → I → ℝ) (b : E J → J → J → J → ℝ) (x : E (I ⊕ J))
    (ha : ∀ k i j, DifferentiableAt ℝ (fun y => a y k i j) (firstCoordinateProjection x))
    (hb : ∀ k i j, DifferentiableAt ℝ (fun y => b y k i j) (secondCoordinateProjection x)) :
    connectionCoordinateDerivative (productConnectionField a b) x =
      productConnectionDerivative (connectionCoordinateDerivative a (firstCoordinateProjection x))
        (connectionCoordinateDerivative b (secondCoordinateProjection x)) := by
  funext l k i j
  rcases l with l | l <;> rcases k with k | k <;> rcases i with i | i <;> rcases j with j | j
  all_goals first
    | exact coordinatePartial_first_left _ _ _ (ha _ _ _)
    | exact coordinatePartial_first_right _ _ _ (ha _ _ _)
    | exact coordinatePartial_second_left _ _ _ (hb _ _ _)
    | exact coordinatePartial_second_right _ _ _ (hb _ _ _)
    | simp [connectionCoordinateDerivative, productConnectionField, productConnectionCoefficients,
        productConnectionDerivative, coordinatePartial]

/-- Scalar curvature in local coordinates, by contraction of the
Ricci tensor computed from the connection coefficients. -/
def coordinateScalarCurvature (g : E I → Matrix I I ℝ) (Γ : E I → I → I → I → ℝ)
    (x : E I) : ℝ :=
  ((g x)⁻¹ * ricciFromConnection (Γ x) (connectionCoordinateDerivative Γ x)).trace

/-- Use the two factor metrics as the two diagonal blocks in
product coordinates. -/
def productCoordinateMetric (g : E I → Matrix I I ℝ) (h : E J → Matrix J J ℝ)
    (x : E (I ⊕ J)) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks (g (firstCoordinateProjection x)) 0 0 (h (secondCoordinateProjection x))

set_option maxHeartbeats 6000000 in
/-- The scalar curvature of the product metric with its product
connection is the sum of the two factor scalar curvatures. -/
theorem coordinateScalarCurvature_product
    (g : E I → Matrix I I ℝ) (h : E J → Matrix J J ℝ)
    (a : E I → I → I → I → ℝ) (b : E J → J → J → J → ℝ) (x : E (I ⊕ J))
    (hg : IsUnit (g (firstCoordinateProjection x)).det)
    (hh : IsUnit (h (secondCoordinateProjection x)).det)
    (ha : ∀ k i j, DifferentiableAt ℝ (fun y => a y k i j) (firstCoordinateProjection x))
    (hb : ∀ k i j, DifferentiableAt ℝ (fun y => b y k i j) (secondCoordinateProjection x)) :
    coordinateScalarCurvature (productCoordinateMetric g h) (productConnectionField a b) x =
      coordinateScalarCurvature g a (firstCoordinateProjection x) +
        coordinateScalarCurvature h b (secondCoordinateProjection x) := by
  unfold coordinateScalarCurvature
  rw [connectionCoordinateDerivative_product a b x ha hb]
  exact scalarFromProductConnection _ _ hg hh _ _ _ _

end

end Uniruledness.AbelianCover
