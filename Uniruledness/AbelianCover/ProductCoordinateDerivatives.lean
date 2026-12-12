import Mathlib.Analysis.Calculus.FDeriv.Pi
import Uniruledness.AbelianCover.ProductRicciCoordinates

/-!
# Derivatives of connection coefficients in product coordinates
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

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

/-- The derivative index of the metric tensor is its first argument. -/
def metricCoordinateDerivative (g : E I → Matrix I I ℝ) (x : E I) :
    I → I → I → ℝ :=
  fun k i j => coordinatePartial (fun y => g y i j) x k

set_option maxHeartbeats 11000000 in
/-- The derivatives of a block product metric stay within their
respective coordinate factors. -/
theorem metricCoordinateDerivative_product
    (g : E I → Matrix I I ℝ) (h : E J → Matrix J J ℝ) (x : E (I ⊕ J))
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (firstCoordinateProjection x))
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (secondCoordinateProjection x)) :
    metricCoordinateDerivative (productCoordinateMetric g h) x =
      productConnectionCoefficients (metricCoordinateDerivative g (firstCoordinateProjection x))
        (metricCoordinateDerivative h (secondCoordinateProjection x)) := by
  funext k i j
  rcases k with k | k <;> rcases i with i | i <;> rcases j with j | j
  all_goals first
    | exact coordinatePartial_first_left _ _ _ (hg _ _)
    | exact coordinatePartial_first_right _ _ _ (hg _ _)
    | exact coordinatePartial_second_left _ _ _ (hh _ _)
    | exact coordinatePartial_second_right _ _ _ (hh _ _)
    | simp [metricCoordinateDerivative, productCoordinateMetric, productConnectionCoefficients,
        coordinatePartial]

/-- The Christoffel symbols of the Levi-Civita connection expressed
in local coordinates. -/
def coordinateChristoffel (g : E I → Matrix I I ℝ) (x : E I) : I → I → I → ℝ :=
  fun k i j => (1 / 2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (metricCoordinateDerivative g x i j l + metricCoordinateDerivative g x j i l -
      metricCoordinateDerivative g x l i j)

set_option maxHeartbeats 13000000 in
/-- The coordinate Levi-Civita coefficients of a product metric are
the product connection coefficients. -/
theorem coordinateChristoffel_product
    (g : E I → Matrix I I ℝ) (h : E J → Matrix J J ℝ) (x : E (I ⊕ J))
    (hg : IsUnit (g (firstCoordinateProjection x)).det)
    (hh : IsUnit (h (secondCoordinateProjection x)).det)
    (hgDiff : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (firstCoordinateProjection x))
    (hhDiff : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (secondCoordinateProjection x)) :
    coordinateChristoffel (productCoordinateMetric g h) x =
      productConnectionField (coordinateChristoffel g) (coordinateChristoffel h) x := by
  have hMetric := metricCoordinateDerivative_product g h x hgDiff hhDiff
  have hInv := productMetric_inverse _ _ hg hh
  funext k i j
  simp only [coordinateChristoffel, hMetric]
  change (1 / 2 : ℝ) * ∑ l, (fromBlocks (g (firstCoordinateProjection x)) 0 0
    (h (secondCoordinateProjection x)))⁻¹ k l * _ = _
  rw [hInv]
  rcases k with k | k <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [productConnectionField, coordinateChristoffel, productConnectionCoefficients,
      Fintype.sum_sum_type]

/-- A metric that is constant in its local coordinates has zero
Levi-Civita coefficients. -/
theorem coordinateChristoffel_const (g : Matrix I I ℝ) :
    coordinateChristoffel (fun _ => g) = fun _ _ _ _ => 0 := by
  funext x k i j
  simp [coordinateChristoffel, metricCoordinateDerivative, coordinatePartial]

set_option maxHeartbeats 8000000 in
/-- The scalar curvature in product metric coordinates is unchanged
when the second factor has a constant metric. -/
theorem coordinateScalarCurvature_product_const
    (g : E I → Matrix I I ℝ) (h : Matrix J J ℝ) (x : E (I ⊕ J))
    (hg : ∀ y, IsUnit (g y).det) (hh : IsUnit h.det)
    (hDiff : ∀ y i j, DifferentiableAt ℝ (fun z => g z i j) y)
    (hChr : ∀ k i j, DifferentiableAt ℝ (fun y => coordinateChristoffel g y k i j)
      (firstCoordinateProjection x)) :
    coordinateScalarCurvature (productCoordinateMetric g (fun _ => h))
      (coordinateChristoffel (productCoordinateMetric g (fun _ => h))) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection x) := by
  have hProd : coordinateChristoffel (productCoordinateMetric g (fun _ => h)) =
      productConnectionField (coordinateChristoffel g) (coordinateChristoffel (fun _ => h)) := by
    funext y
    exact coordinateChristoffel_product g (fun _ => h) y (hg _) hh (hDiff _)
      (fun i j => differentiableAt_const (h i j))
  rw [hProd, coordinateChristoffel_const h]
  rw [coordinateScalarCurvature_product g (fun _ => h) (coordinateChristoffel g)
    (fun _ _ _ _ => 0) x (hg _) hh hChr (fun _ _ _ => differentiableAt_const 0)]
  have hZero : coordinateScalarCurvature (fun _ => h) (fun _ _ _ _ => 0)
      (secondCoordinateProjection x) = 0 := by
    have hRicci : (ricciFromConnection (fun _ _ _ : J => 0)
        (connectionCoordinateDerivative (fun _ _ _ _ => 0) (secondCoordinateProjection x))) = 0 := by
      ext i j
      simp [ricciFromConnection, connectionCoordinateDerivative, coordinatePartial]
    simp [coordinateScalarCurvature, hRicci]
  rw [hZero, add_zero]

end

end Uniruledness.AbelianCover
