import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Uniruledness.AbelianCover.ProductCoordinateDerivatives

/-!
# The coordinate Levi-Civita connection
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Lower the output index of a connection with the metric matrix. -/
def coordinateConnectionLowered (G : Matrix I I ℝ) (Γ : I → I → I → ℝ)
    (k i j : I) : ℝ := (G *ᵥ fun l => Γ l i j) k

private theorem metricCoordinateDerivative_symmetric (g : (I → ℝ) → Matrix I I ℝ) (x : I → ℝ)
    (hSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a i j : I) :
    metricCoordinateDerivative g x a i j = metricCoordinateDerivative g x a j i := by
  have h : (fun y => g y i j) =ᶠ[𝓝 x] fun y => g y j i := hSymm.mono (fun _ hy => hy i j)
  unfold metricCoordinateDerivative coordinatePartial
  rw [h.fderiv_eq (𝕜 := ℝ)]

/-- Lowering the output index eliminates the inverse metric from the
Christoffel formula. -/
theorem coordinateChristoffel_lowered (g : (I → ℝ) → Matrix I I ℝ) (x : I → ℝ)
    (hG : IsUnit (g x).det) (k i j : I) :
    coordinateConnectionLowered (g x) (coordinateChristoffel g x) k i j =
      (1 / 2 : ℝ) * (metricCoordinateDerivative g x i j k + metricCoordinateDerivative g x j i k -
        metricCoordinateDerivative g x k i j) := by
  let u (l : I) := (1 / 2 : ℝ) *
    (metricCoordinateDerivative g x i j l + metricCoordinateDerivative g x j i l -
      metricCoordinateDerivative g x l i j)
  have hu : (fun l => coordinateChristoffel g x l i j) = (g x)⁻¹ *ᵥ u := by
    funext l
    simp only [coordinateChristoffel, Matrix.mulVec, dotProduct, u, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  change ((g x) *ᵥ (fun l => coordinateChristoffel g x l i j)) k = u k
  rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- Symmetry of the metric makes the two lower Christoffel indices
symmetric, the coordinate condition for zero torsion. -/
theorem coordinateChristoffel_lower_indices_symm (g : (I → ℝ) → Matrix I I ℝ) (x : I → ℝ)
    (hSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (k i j : I) :
    coordinateChristoffel g x k i j = coordinateChristoffel g x k j i := by
  unfold coordinateChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [metricCoordinateDerivative_symmetric g x hSymm l i j]
  ring

/-- The coordinate Christoffel symbols satisfy metric compatibility. -/
theorem coordinateChristoffel_metric_compatible (g : (I → ℝ) → Matrix I I ℝ) (x : I → ℝ)
    (hG : IsUnit (g x).det) (hSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (i j k : I) :
    metricCoordinateDerivative g x i j k =
      coordinateConnectionLowered (g x) (coordinateChristoffel g x) k i j +
        coordinateConnectionLowered (g x) (coordinateChristoffel g x) j i k := by
  rw [coordinateChristoffel_lowered g x hG k i j, coordinateChristoffel_lowered g x hG j i k,
    metricCoordinateDerivative_symmetric g x hSymm i k j]
  ring

/-- Symmetry of the lower indices and metric compatibility determine
the coordinate connection uniquely. -/
theorem coordinateChristoffel_unique (g : (I → ℝ) → Matrix I I ℝ) (x : I → ℝ)
    (hG : IsUnit (g x).det) (Γ : I → I → I → ℝ)
    (hTorsion : ∀ k i j, Γ k i j = Γ k j i)
    (hMetric : ∀ i j k, metricCoordinateDerivative g x i j k =
      coordinateConnectionLowered (g x) Γ k i j + coordinateConnectionLowered (g x) Γ j i k) :
    Γ = coordinateChristoffel g x := by
  have hSwap (k i j : I) : coordinateConnectionLowered (g x) Γ k i j =
      coordinateConnectionLowered (g x) Γ k j i := by
    unfold coordinateConnectionLowered
    rw [show (fun l => Γ l i j) = (fun l => Γ l j i) from funext (fun l => hTorsion l i j)]
  have hLower (k i j : I) : coordinateConnectionLowered (g x) Γ k i j =
      coordinateConnectionLowered (g x) (coordinateChristoffel g x) k i j := by
    rw [coordinateChristoffel_lowered g x hG]
    have a := hMetric i j k
    have b := hMetric j i k
    have c := hMetric k i j
    rw [hSwap k j i] at b
    rw [hSwap j k i, hSwap i k j] at c
    linarith
  have hBasis (i j : I) : (fun k => Γ k i j) = (fun k => coordinateChristoffel g x k i j) := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (g x)).mpr hG)
    funext k
    exact hLower k i j
  funext k i j
  exact congrFun (hBasis i j) k

end

end Uniruledness.AbelianCover
