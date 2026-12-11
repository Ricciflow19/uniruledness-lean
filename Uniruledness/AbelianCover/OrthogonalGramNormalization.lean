import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Instances.Matrix

/-!
# Gram square roots commute with orthogonal changes of frame
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped MatrixOrder Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive square root of a Gram matrix is equivariant under a
unitary change of coordinates. In particular, this applies to real
orthogonal changes between the exceptional-wall framings. -/
theorem gram_sqrt_unitary_conjugation (G U : Matrix n n ℝ) (hG : G.PosSemidef)
    (hU : U * Uᴴ = 1) :
    CFC.sqrt (Uᴴ * G * U) = Uᴴ * CFC.sqrt G * U := by
  have hPos : (Uᴴ * G * U).PosSemidef := hG.conjTranspose_mul_mul_same U
  have hSqrt : (CFC.sqrt G).PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hCandidate : (Uᴴ * CFC.sqrt G * U).PosSemidef := hSqrt.conjTranspose_mul_mul_same U
  have hSquare : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hSq : (Uᴴ * CFC.sqrt G * U) * (Uᴴ * CFC.sqrt G * U) = Uᴴ * G * U := by
    calc
      _ = Uᴴ * CFC.sqrt G * (U * Uᴴ) * CFC.sqrt G * U := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_assoc Uᴴ, hSquare]
  exact (CFC.sqrt_eq_iff _ _ hPos.nonneg hCandidate.nonneg).mpr hSq

/-- Positive matrix square roots vary continuously with the Gram
matrix. -/
theorem gram_sqrt_continuousOn :
    ContinuousOn (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ) {A | A.PosSemidef} := by
  have hC : ContinuousOn (fun A : Matrix n n ℝ => cfc NNReal.sqrt A) {A | A.PosSemidef} :=
    ContinuousOn.cfc_nnreal_of_mem_nhdsSet NNReal.sqrt Filter.univ_mem continuous_id.continuousOn
      (fun _ hA => hA.nonneg) NNReal.continuous_sqrt.continuousOn
  exact hC.congr (fun _ _ => CFC.sqrt_eq_cfc)

/-- The positive inverse square root used to orthonormalize a frame
with a positive definite Gram matrix. -/
def gramNormalization (G : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt G⁻¹

theorem gramNormalization_continuousOn :
    ContinuousOn (gramNormalization : Matrix n n ℝ → Matrix n n ℝ) {A | A.PosDef} := by
  have hInverse : ContinuousOn (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) {A | A.PosDef} := by
    intro G hG
    have hDet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    apply (continuousAt_matrix_inv G ?_).continuousWithinAt
    obtain ⟨u, hu⟩ := hDet
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact gram_sqrt_continuousOn.comp hInverse (fun _ hG => hG.inv.posSemidef)

/-- Normalizing a positive Gram matrix gives an orthonormal basis. -/
theorem gramNormalization_orthonormal (G : Matrix n n ℝ) (hG : G.PosDef) :
    (gramNormalization G)ᴴ * G * gramNormalization G = 1 := by
  let R := CFC.sqrt G
  have hSquare : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hR : IsUnit R := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).mpr hG.isUnit
  have hDet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hHerm : (gramNormalization G)ᴴ = gramNormalization G :=
    (CFC.sqrt_nonneg G⁻¹).posSemidef.isHermitian.eq
  have hInv : gramNormalization G = R⁻¹ := (hG.posSemidef.inv_sqrt).symm
  rw [hHerm, hInv, ← hSquare]
  calc
    R⁻¹ * (R * R) * R⁻¹ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [mul_assoc]
    _ = 1 := by rw [R.nonsing_inv_mul hDet, R.mul_nonsing_inv hDet, mul_one]

theorem gramNormalization_det_pos (G : Matrix n n ℝ) (hG : G.PosDef) :
    0 < (gramNormalization G).det := by
  have hPos : (gramNormalization G).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hN : IsUnit (gramNormalization G) :=
    (CFC.isUnit_sqrt_iff G⁻¹ hG.inv.posSemidef.nonneg).mpr hG.inv.isUnit
  have hDet := (Matrix.isUnit_iff_isUnit_det (gramNormalization G)).mp hN
  exact lt_of_le_of_ne hPos.det_nonneg (isUnit_iff_ne_zero.mp hDet).symm

/-- Orthonormalizing either side of an orthogonal transition preserves
the same transition. -/
theorem gramNormalization_unitary_conjugation (G U : Matrix n n ℝ) (hG : G.PosDef)
    (hU : U * Uᴴ = 1) :
    gramNormalization (Uᴴ * G * U) = Uᴴ * gramNormalization G * U := by
  have hDet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hU' : Uᴴ * U = 1 := Matrix.mul_eq_one_comm.mp hU
  have hConj : (Uᴴ * G * U)⁻¹ = Uᴴ * G⁻¹ * U := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = Uᴴ * G⁻¹ * (U * Uᴴ) * G * U := by simp only [mul_assoc]
      _ = 1 := by rw [hU, mul_one, mul_assoc Uᴴ, G.nonsing_inv_mul hDet, mul_one, hU']
  simp only [gramNormalization, hConj]
  exact gram_sqrt_unitary_conjugation G⁻¹ U hG.inv.posSemidef hU

/-- The transition relating the two frames is unchanged when both are
orthonormalized for another positive definite metric. -/
theorem gramNormalizedFrame_change {m : Type*} (F : Matrix m n ℝ) (G U : Matrix n n ℝ)
    (hG : G.PosDef) (hU : U * Uᴴ = 1) :
    (F * U) * gramNormalization (Uᴴ * G * U) = (F * gramNormalization G) * U := by
  rw [gramNormalization_unitary_conjugation G U hG hU]
  calc
    _ = F * (U * Uᴴ) * gramNormalization G * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one]

end

end Uniruledness.AbelianCover
