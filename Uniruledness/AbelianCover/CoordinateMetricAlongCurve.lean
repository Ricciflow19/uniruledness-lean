import Uniruledness.AbelianCover.CoordinateGeodesicFlow
import Uniruledness.AbelianCover.CoordinateLeviCivita

/-! Metric compatibility along curves and conservation of geodesic speed. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

/-- The differential of the metric matrix in a given coordinate direction. -/
def coordinateMetricDirectionalDerivative (g : V (I := I) → Matrix I I ℝ) (x a : V (I := I)) : Matrix I I ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun y => g y i j) x a

private theorem coordinateMetricDirectionalDerivative_apply_sum (g : V (I := I) → Matrix I I ℝ)
    (x a : V (I := I)) (i j : I) :
    coordinateMetricDirectionalDerivative g x a i j = ∑ k, a k * metricCoordinateDerivative g x k i j := by
  have hBasis (k : I) : Pi.single k (a k) = a k • (Pi.single k 1 : V (I := I)) := by
    ext l
    by_cases h : l = k <;> simp [h]
  have hSum : (∑ k, Pi.single k (a k)) = a := by
    ext l
    simp
  change fderiv ℝ (fun y => g y i j) x a = _
  calc
    _ = fderiv ℝ (fun y => g y i j) x (∑ k, Pi.single k (a k)) := congrArg _ hSum.symm
    _ = _ := by simp only [map_sum, hBasis, map_smul, smul_eq_mul, metricCoordinateDerivative, coordinatePartial]

/-- In a coordinate direction, the metric differential is the sum of
the two contractions with the Levi-Civita connection. -/
theorem coordinateMetricDirectionalDerivative_connection (g : V (I := I) → Matrix I I ℝ)
    (x a : V (I := I)) (hDet : IsUnit (g x).det)
    (hSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) :
    let C := coordinateConnectionMatrix (coordinateChristoffel g x) a
    coordinateMetricDirectionalDerivative g x a = Cᵀ * g x + g x * C := by
  let Γ := coordinateChristoffel g x
  let C := coordinateConnectionMatrix Γ a
  ext i j
  have hFirst : ∑ k, a k * coordinateConnectionLowered (g x) Γ j k i = (Cᵀ * g x) i j := by
    simp only [coordinateConnectionLowered, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, C, coordinateConnectionMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    rw [hSymm.self_of_nhds j l]
    ring
  have hSecond : ∑ k, a k * coordinateConnectionLowered (g x) Γ i k j = (g x * C) i j := by
    simp only [coordinateConnectionLowered, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      C, coordinateConnectionMatrix, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [coordinateMetricDirectionalDerivative_apply_sum, Matrix.add_apply, ← hFirst, ← hSecond]
  simp only [coordinateChristoffel_metric_compatible g x hDet hSymm, mul_add, Finset.sum_add_distrib, Γ]

omit [DecidableEq I] in
private theorem coordinateMetricPairAlong_hasDerivAt (g : V (I := I) → Matrix I I ℝ)
    (x u w : ℝ → V (I := I)) (t : ℝ) (a b c : V (I := I))
    (hx : HasDerivAt x a t) (hu : HasDerivAt u b t) (hw : HasDerivAt w c t)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (x t)) :
    HasDerivAt (fun s => u s ⬝ᵥ (g (x s) *ᵥ w s))
      (b ⬝ᵥ (g (x t) *ᵥ w t) + u t ⬝ᵥ
        (coordinateMetricDirectionalDerivative g (x t) a *ᵥ w t + g (x t) *ᵥ c)) t := by
  let D := coordinateMetricDirectionalDerivative g (x t) a
  have hG (i j : I) : HasDerivAt (fun s => g (x s) i j) (D i j) t :=
    (hg i j).hasFDerivAt.comp_hasDerivAt t hx
  have hW (i : I) : HasDerivAt (fun s => w s i) (c i) t :=
    (ContinuousLinearMap.proj i : V (I := I) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have hU (i : I) : HasDerivAt (fun s => u s i) (b i) t :=
    (ContinuousLinearMap.proj i : V (I := I) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hGW (i : I) : HasDerivAt (fun s => (g (x s) *ᵥ w s) i) ((D *ᵥ w t + g (x t) *ᵥ c) i) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hG i j).fun_mul (hW j))
    simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.add_apply] using h
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hU i).fun_mul (hGW i))
  simpa only [dotProduct, Finset.sum_add_distrib] using h

/-- Along a curve the derivative of the metric pairing is the sum of
the pairings with the two covariant derivatives. -/
theorem coordinateMetricPairAlong_covariant_hasDerivAt (g : V (I := I) → Matrix I I ℝ)
    (x u w : ℝ → V (I := I)) (t : ℝ) (a b c : V (I := I))
    (hx : HasDerivAt x a t) (hu : HasDerivAt u b t) (hw : HasDerivAt w c t)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (x t)) (hDet : IsUnit (g (x t)).det)
    (hSymm : ∀ᶠ y in 𝓝 (x t), ∀ i j, g y i j = g y j i) :
    let C := coordinateConnectionMatrix (coordinateChristoffel g (x t)) a
    HasDerivAt (fun s => u s ⬝ᵥ (g (x s) *ᵥ w s))
      ((b + C *ᵥ u t) ⬝ᵥ (g (x t) *ᵥ w t) +
        u t ⬝ᵥ (g (x t) *ᵥ (c + C *ᵥ w t))) t := by
  let C := coordinateConnectionMatrix (coordinateChristoffel g (x t)) a
  have hComp : coordinateMetricDirectionalDerivative g (x t) a = Cᵀ * g (x t) + g (x t) * C :=
    coordinateMetricDirectionalDerivative_connection g (x t) a hDet hSymm
  have hT : u t ⬝ᵥ (Cᵀ *ᵥ (g (x t) *ᵥ w t)) = (C *ᵥ u t) ⬝ᵥ (g (x t) *ᵥ w t) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  convert coordinateMetricPairAlong_hasDerivAt g x u w t a b c hx hu hw hg using 1
  simp only [hComp, add_dotProduct, dotProduct_add, Matrix.add_mulVec, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, hT]
  abel

/-- A solution of the local geodesic equation has zero derivative of
its squared speed. -/
theorem coordinateGeodesicEnergy_hasDerivAt_zero (g : V (I := I) → Matrix I I ℝ)
    (α : ℝ → V (I := I) × V (I := I)) (t : ℝ)
    (hα : HasDerivAt α (coordinateGeodesicVectorField g (α t)) t)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (α t).1)
    (hDet : IsUnit (g (α t).1).det) (hSymm : ∀ᶠ y in 𝓝 (α t).1, ∀ i j, g y i j = g y j i) :
    HasDerivAt (fun s => (α s).2 ⬝ᵥ (g (α s).1 *ᵥ (α s).2)) 0 t := by
  let C := coordinateConnectionMatrix (coordinateChristoffel g (α t).1) (α t).2
  have hX : HasDerivAt (fun s => (α s).1) (α t).2 t := hα.fst
  have hU : HasDerivAt (fun s => (α s).2) (-(C *ᵥ (α t).2)) t := hα.snd
  have h := coordinateMetricPairAlong_covariant_hasDerivAt g (fun s => (α s).1) (fun s => (α s).2)
    (fun s => (α s).2) t (α t).2 _ _ hX hU hU hg hDet hSymm
  simpa only [C, neg_add_cancel, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero, add_zero] using h

end

end Uniruledness.AbelianCover
