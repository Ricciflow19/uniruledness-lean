import Mathlib.Data.Matrix.Block
import Uniruledness.AbelianCover.MetricMixedDeterminant

/-!
# Contraction of product curvature tensors
-/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem relativeTrace_fromBlocks_trace (A : Matrix I I R) (B : Matrix J J R) :
    (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

private theorem fromBlocks_diag_mul (A C : Matrix I I R) (B D : Matrix J J R) :
    fromBlocks A 0 0 B * fromBlocks C 0 0 D = fromBlocks (A * C) 0 0 (B * D) := by
  rw [fromBlocks_multiply]
  simp

/-- The inverse product metric has the inverse metrics on its two
diagonal blocks. -/
theorem productMetric_inverse
    (A : Matrix I I R) (B : Matrix J J R) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (fromBlocks A 0 0 B)⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ := by
  let G := fromBlocks A 0 0 B
  let H := fromBlocks A⁻¹ 0 0 B⁻¹
  have hG : IsUnit G.det := by
    change IsUnit (fromBlocks A 0 0 B).det
    rw [det_fromBlocks_zero₂₁]
    exact hA.mul hB
  have hGH : G * H = 1 := by
    change fromBlocks A 0 0 B * fromBlocks A⁻¹ 0 0 B⁻¹ = 1
    rw [fromBlocks_diag_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_nonsing_inv B hB, fromBlocks_one]
  change G⁻¹ = H
  calc
    _ = G⁻¹ * 1 := by rw [mul_one]
    _ = G⁻¹ * (G * H) := by rw [hGH]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]

/-- Contracting the curvature blocks of a product by its metric is
the sum of the two relative traces. -/
theorem productMetric_relativeTrace
    (A C : Matrix I I R) (B D : Matrix J J R) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    ((fromBlocks A 0 0 B)⁻¹ * fromBlocks C 0 0 D).trace =
      (A⁻¹ * C).trace + (B⁻¹ * D).trace := by
  rw [productMetric_inverse A B hA hB, fromBlocks_diag_mul, relativeTrace_fromBlocks_trace]

/-- If the second factor is flat, contraction of the product
curvature has exactly the value on the first factor. -/
theorem productMetric_relativeTrace_of_flat
    (A C : Matrix I I R) (B : Matrix J J R) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    ((fromBlocks A 0 0 B)⁻¹ * fromBlocks C 0 0 (0 : Matrix J J R)).trace = (A⁻¹ * C).trace := by
  rw [productMetric_relativeTrace A C B 0 hA hB, Matrix.mul_zero, Matrix.trace_zero, add_zero]

end

end Uniruledness.AbelianCover
