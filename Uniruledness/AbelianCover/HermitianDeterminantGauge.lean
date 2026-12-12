import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mixed logarithmic curvature in a Hermitian metric frame
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {K F : Type*} [CommRing K] [Field F] [Algebra K F]

/-- The logarithmic derivative can be written without choosing a logarithm. -/
def logarithmicDerivative (d : Derivation K F F) (a : F) : F := a⁻¹ * d a

theorem logarithmicDerivative_mul (d : Derivation K F F) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    logarithmicDerivative d (a * b) = logarithmicDerivative d a + logarithmicDerivative d b := by
  unfold logarithmicDerivative
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp [ha, hb] <;> ring

/-- Multiplication by a holomorphic factor and an antiholomorphic
factor leaves the mixed logarithmic derivative unchanged. -/
theorem mixedLogarithmicDerivative_gauge
    (d e : Derivation K F F) (hComm : ∀ a, e (d a) = d (e a))
    {a u v : F} (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (huAnti : e u = 0) (hvHol : d v = 0) :
    e (logarithmicDerivative d (a * u * v)) = e (logarithmicDerivative d a) := by
  have huLog : e (logarithmicDerivative d u) = 0 := by
    unfold logarithmicDerivative
    rw [Derivation.leibniz, hComm u, huAnti, map_zero, smul_zero, zero_add]
    simp [Derivation.leibniz_inv, huAnti]
  have hvLog : logarithmicDerivative d v = 0 := by
    simp [logarithmicDerivative, hvHol]
  rw [logarithmicDerivative_mul d (mul_ne_zero ha hu) hv, logarithmicDerivative_mul d ha hu,
    hvLog, add_zero, map_add, huLog, add_zero]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The mixed logarithmic derivative of the determinant of a Hermitian
metric is invariant under a holomorphic change of frame. The map
`c` gives the conjugate coefficients of the new frame. -/
theorem hermitianDeterminant_mixedLogarithmicDerivative_changeFrame
    (c : F →+* F) (d e : Derivation K F F) (hComm : ∀ a, e (d a) = d (e a))
    (H G : Matrix n n F) (hH : H.det ≠ 0) (hG : G.det ≠ 0)
    (hHol : e G.det = 0) (hAnti : d (c G.det) = 0) :
    e (logarithmicDerivative d (((G.map c).transpose * H * G).det)) =
      e (logarithmicDerivative d H.det) := by
  have hDet : (G.map c).det = c G.det := (c.map_det G).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hDet]
  rw [show c G.det * H.det * G.det = H.det * G.det * c G.det by ring]
  have hC : c G.det ≠ 0 := by simpa only [map_zero] using (RingHom.injective c).ne hG
  exact mixedLogarithmicDerivative_gauge d e hComm hH hG hC hHol hAnti

end

end Uniruledness.AbelianCover
