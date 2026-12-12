import Uniruledness.AbelianCover.RiemannianCoordinateMetric
import Uniruledness.AbelianCover.ProductCoordinateDerivatives

/-!
# Block coefficients of the native smooth product metric
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousLinearMap Matrix Set
open scoped ContDiff Manifold

noncomputable section

variable {I J E F M N : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ω M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) ω N]

variable {n : ℕ∞ω}

private abbrev NativeMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ω M] (n : ℕ∞ω) :=
  ContMDiffRiemannianMetric (𝓘(ℝ, E)) n E (TangentSpace (M := M) (𝓘(ℝ, E)))

private abbrev ProdModel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := (𝓘(ℝ, E)).prod (𝓘(ℝ, F))

private def productBasisCoordinates
    (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) (x : I ⊕ J → ℝ) : E × F :=
  (e (firstCoordinateProjection x), f (secondCoordinateProjection x))

/-- Read the native product metric on the coordinate vectors indexed
by the disjoint union of the factor bases. -/
def riemannianProductMetricCoordinateMatrix
    (g : NativeMetric E M n) (h : NativeMetric F N n) (p : M × N)
    (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) (x : I ⊕ J → ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  let q := ((chartAt E p.1).symm (e (firstCoordinateProjection x)),
    (chartAt F p.2).symm (f (secondCoordinateProjection x)))
  let K := ProdModel E F
  let inner := (trivializationAt (E × F →L[ℝ] E × F →L[ℝ] ℝ)
    (fun y : M × N => TangentSpace K y →L[ℝ] TangentSpace K y →L[ℝ] ℝ) p
      ⟨q, (productRiemannianMetric g h).inner q⟩).2
  fun i j => inner (productBasisCoordinates e f (Pi.single i 1))
    (productBasisCoordinates e f (Pi.single j 1))

private theorem productBasisCoordinates_inl
    (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) (i : I) :
    productBasisCoordinates e f (Pi.single (Sum.inl i) 1) = (e (Pi.single i 1), 0) := by
  have h₁ : firstCoordinateProjection (Pi.single (Sum.inl i : I ⊕ J) (1 : ℝ)) = Pi.single i 1 := by
    funext j
    simp [firstCoordinateProjection, Pi.single_apply]
  have h₂ : secondCoordinateProjection (Pi.single (Sum.inl i : I ⊕ J) (1 : ℝ)) = 0 := by
    funext j
    simp [secondCoordinateProjection, Pi.single_apply]
  simp [productBasisCoordinates, h₁, h₂]

private theorem productBasisCoordinates_inr
    (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) (j : J) :
    productBasisCoordinates e f (Pi.single (Sum.inr j) 1) = (0, f (Pi.single j 1)) := by
  have h₁ : firstCoordinateProjection (Pi.single (Sum.inr j : I ⊕ J) (1 : ℝ)) = 0 := by
    funext i
    simp [firstCoordinateProjection, Pi.single_apply]
  have h₂ : secondCoordinateProjection (Pi.single (Sum.inr j : I ⊕ J) (1 : ℝ)) = Pi.single j 1 := by
    funext i
    simp [secondCoordinateProjection, Pi.single_apply]
  simp [productBasisCoordinates, h₁, h₂]

/-- The metric constructed on the native tangent bundle has the
block coordinate matrix used by the product curvature formula. -/
theorem riemannianProductMetricCoordinateMatrix_eq
    (g : NativeMetric E M n) (h : NativeMetric F N n) (p : M × N)
    (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) (x : I ⊕ J → ℝ)
    (hx : e (firstCoordinateProjection x) ∈ (chartAt E p.1).target)
    (hy : f (secondCoordinateProjection x) ∈ (chartAt F p.2).target) :
    riemannianProductMetricCoordinateMatrix g h p e f x =
      productCoordinateMetric (riemannianMetricCoordinateMatrix g p.1 e)
        (riemannianMetricCoordinateMatrix h p.2 f) x := by
  let q := ((chartAt E p.1).symm (e (firstCoordinateProjection x)),
    (chartAt F p.2).symm (f (secondCoordinateProjection x)))
  have hq : q ∈ (chartAt (ModelProd E F) p).source := by
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_toPartialHomeomorph,
      PartialEquiv.prod_source]
    exact ⟨(chartAt E p.1).map_target hx, (chartAt F p.2).map_target hy⟩
  ext i j
  change ((trivializationAt (E × F →L[ℝ] E × F →L[ℝ] ℝ)
    (fun y : M × N => TangentSpace (ProdModel E F) y →L[ℝ]
      TangentSpace (ProdModel E F) y →L[ℝ] ℝ) p ⟨q, (productRiemannianMetric g h).inner q⟩).2
        (productBasisCoordinates e f (Pi.single i 1))) (productBasisCoordinates e f (Pi.single j 1)) = _
  rw [productRiemannianMetric_chartForm g h p q hq]
  cases i <;> cases j <;> simp [productBasisCoordinates_inl, productBasisCoordinates_inr,
    productCoordinateMetric, riemannianMetricCoordinateMatrix_apply, q]

end

end Uniruledness.AbelianCover
