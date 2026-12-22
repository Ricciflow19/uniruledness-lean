import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# Metric compatibility of the Hermitian matrix connection
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped Matrix Topology

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Real entrywise derivative of a complex metric matrix in a fixed direction. -/
abbrev hermitianDerivativeMatrix (H : E → Matrix I I ℂ) (x v : E) : Matrix I I ℂ :=
  Matrix.of (fun i j => fderiv ℝ (fun y => H y i j) x v)

/-- The real derivative of a locally Hermitian matrix remains Hermitian. -/
theorem hermitianDerivativeMatrix_isHermitian (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) : (hermitianDerivativeMatrix H x v).IsHermitian := by
  change (hermitianDerivativeMatrix H x v)ᴴ = hermitianDerivativeMatrix H x v
  ext i j
  have hEntry : (fun y => H y i j) =ᶠ[𝓝 x] fun y => Complex.conjCLE (H y j i) := by
    filter_upwards [hHerm] with y hy
    exact (congrArg (fun A : Matrix I I ℂ => A i j) hy.eq).symm
  have hD : HasFDerivAt (fun y => Complex.conjCLE (H y j i))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y => H y j i) x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hH j i).hasFDerivAt
  have hEq := (hEntry.fderiv (𝕜 := ℝ)).self_of_nhds
  rw [hD.fderiv] at hEq
  exact (congrArg (fun L : E →L[ℝ] ℂ => L v) hEq).symm

/-- The `(1,0)` directional differential of a complex metric matrix. -/
def hermitianMatrixPartial (H : E → Matrix I I ℂ) (x v : E) : Matrix I I ℂ :=
  (2 : ℂ)⁻¹ • (hermitianDerivativeMatrix H x v - Complex.I • hermitianDerivativeMatrix H x (Complex.I • v))

/-- The holomorphic directional derivative of the metric matrix
and its Hermitian adjoint recover its full real directional derivative. -/
theorem hermitianMatrixPartial_add_adjoint (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) :
    hermitianMatrixPartial H x v + (hermitianMatrixPartial H x v)ᴴ =
      Matrix.of (fun i j => fderiv ℝ (fun y => H y i j) x v) := by
  let D := hermitianDerivativeMatrix H x v
  let B := hermitianDerivativeMatrix H x (Complex.I • v)
  have hD : Dᴴ = D := (hermitianDerivativeMatrix_isHermitian H x v hH hHerm).eq
  have hB : Bᴴ = B := (hermitianDerivativeMatrix_isHermitian H x (Complex.I • v) hH hHerm).eq
  ext i j
  have hDij : star (D j i) = D i j := congrArg (fun M : Matrix I I ℂ => M i j) hD
  have hBij : star (B j i) = B i j := congrArg (fun M : Matrix I I ℂ => M i j) hB
  change (2 : ℂ)⁻¹ * (D i j - Complex.I * B i j) +
    star ((2 : ℂ)⁻¹ * (D j i - Complex.I * B j i)) = D i j
  rw [star_mul, star_sub, star_mul, hDij, hBij]
  have hTwo : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [hTwo, show star Complex.I = -Complex.I by simp]
  ring

/-- The matrix `H⁻¹ ∂H` satisfies the metric
compatibility equation in each real direction. -/
theorem hermitianMatrixPartial_metricCompatibility (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) (hInv : IsUnit (H x).det) :
    let A := (H x)⁻¹ * hermitianMatrixPartial H x v
    Aᴴ * H x + H x * A = Matrix.of (fun i j => fderiv ℝ (fun y => H y i j) x v) := by
  dsimp only
  rw [Matrix.conjTranspose_mul, hHerm.self_of_nhds.inv.eq, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hInv, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hInv,
    add_comm]
  exact hermitianMatrixPartial_add_adjoint H x v hH hHerm

end

end Uniruledness.AbelianCover
