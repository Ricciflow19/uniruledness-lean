import Uniruledness.AbelianCover.KahlerDeterminantScalarWedge

/-!
# Recovering Hermitian frame changes from the associated two-form
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

private theorem matrixPair_single (H : Mat) (i j : I) (a b : ℂ) :
    (star (Pi.single i a) ⬝ᵥ (H *ᵥ Pi.single j b)) = star a * H i j * b := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite, ite_mul, mul_assoc]

/-- The Hermitian matrices in two complex frames are related by
congruence if their associated real alternating forms agree by pullback. -/
theorem hermitianCoordinateMatrix_eq_of_twoForm_pullback (H G P : Mat) (η ζ : TwoForm)
    (hη : ∀ i j : I, ∀ a b : ℂ, η ![Pi.single i a, Pi.single j b] = (star a * H i j * b).im)
    (hζ : ∀ i j : I, ∀ a b : ℂ, ζ ![Pi.single i a, Pi.single j b] = (star a * G i j * b).im)
    (hPull : ∀ u v : V, η ![u, v] = ζ ![P *ᵥ u, P *ᵥ v]) :
    H = Pᴴ * G * P := by
  have hPair (u v : V) :
      (star u ⬝ᵥ (H *ᵥ v)).im = (star u ⬝ᵥ ((Pᴴ * G * P) *ᵥ v)).im := by
    calc
      _ = η ![u, v] := (hermitianCoordinateTwoForm_apply H η hη u v).symm
      _ = ζ ![P *ᵥ u, P *ᵥ v] := hPull u v
      _ = (star (P *ᵥ u) ⬝ᵥ (G *ᵥ (P *ᵥ v))).im := hermitianCoordinateTwoForm_apply G ζ hζ _ _
      _ = _ := by rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  ext i j : 1
  apply Complex.ext
  · have h := hPair (Pi.single i 1) (Pi.single j Complex.I)
    simpa only [matrixPair_single, star_one, one_mul, Complex.mul_I_im] using h
  · have h := hPair (Pi.single i 1) (Pi.single j 1)
    simpa only [matrixPair_single, star_one, one_mul, mul_one] using h

end

end Uniruledness.AbelianCover
