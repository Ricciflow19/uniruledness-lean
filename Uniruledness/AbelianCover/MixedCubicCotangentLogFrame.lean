import Uniruledness.AbelianCover.MixedCubicCotangentCoefficients

/-!
# Logarithmic frames at simultaneous cubic branches
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The pullback of the regular or logarithmic base coordinate
covector, with the factor three absorbed in its analytic coefficient. -/
def mixedCubicCotangentFrameMultiplier (B : Finset (Fin 3)) (a : Fin 3 → Fin 3)
    (x : V) (i : Fin 3) : ℂ :=
  if i ∈ B then (if a i = 0 then x i ^ 2 else (x i)⁻¹) else 1

private theorem coordinateWeightFactor (t : ℂ) (ht : t ≠ 0) (a : Fin 3) :
    t ^ (cubicNormalWeight a : ℕ) =
      t ^ (a : ℕ) * (if a = 0 then t ^ 2 else t⁻¹) := by
  fin_cases a
  · change t ^ 2 = t ^ 0 * t ^ 2
    rw [pow_zero, one_mul]
  · change t ^ 0 = t ^ 1 * t⁻¹
    rw [pow_zero, pow_one, mul_inv_cancel₀ ht]
  · change t ^ 1 = t ^ 2 * t⁻¹
    rw [show t ^ 2 = t * t by ring, mul_assoc, mul_inv_cancel₀ ht, mul_one, pow_one]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single product of the branch powers accounts for all the
cotangent coefficients. An active coordinate has a regular
pullback factor at weight zero and a logarithmic one otherwise. -/
theorem mixedCubicCotangentCoefficientWeight_prod
    (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (x : V) (i : Fin 3)
    (hx : ∀ j ∈ B, x j ≠ 0) :
    (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight a i j : ℕ)) =
      (∏ j ∈ B, x j ^ (a j : ℕ)) * mixedCubicCotangentFrameMultiplier B a x i := by
  classical
  by_cases hi : i ∈ B
  · have hP : ∏ j ∈ B.erase i, x j ^ (cubicCotangentCoefficientWeight a i j : ℕ) =
        ∏ j ∈ B.erase i, x j ^ (a j : ℕ) := by
      apply Finset.prod_congr rfl
      intro j hj
      have h : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp [cubicCotangentCoefficientWeight, h]
    rw [← Finset.prod_erase_mul B (fun j => x j ^ (cubicCotangentCoefficientWeight a i j : ℕ)) hi,
      ← Finset.prod_erase_mul B (fun j => x j ^ (a j : ℕ)) hi]
    rw [hP]
    simp only [cubicCotangentCoefficientWeight, ite_true, mixedCubicCotangentFrameMultiplier, hi]
    rw [coordinateWeightFactor _ (hx i hi), ← mul_assoc]
  · rw [mixedCubicCotangentFrameMultiplier, ite_eq_right hi, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    have h : i ≠ j := fun he => hi (he.symm ▸ hj)
    simp [cubicCotangentCoefficientWeight, h]

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complete covector in the common regular and logarithmic
frame of the active cubic branch coordinates. -/
theorem mixedCubicCotangent_apply_logFrame
    (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (x : V) (g : Fin 3 → ℂ) (ω : V →L[ℂ] ℂ)
    (hx : ∀ j ∈ B, x j ≠ 0)
    (hω : ∀ i, ω (Pi.single i 1) =
      (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight a i j : ℕ)) * g i)
    (v : V) :
    ω v = (∏ j ∈ B, x j ^ (a j : ℕ)) *
      ∑ i, mixedCubicCotangentFrameMultiplier B a x i * g i * v i := by
  calc
    ω v = ω (∑ i : Fin 3, v i • Pi.single i (1 : ℂ)) :=
      congrArg ω (pi_eq_sum_univ' v)
    _ = ∑ i, (∏ j ∈ B, x j ^ (a j : ℕ)) *
        (mixedCubicCotangentFrameMultiplier B a x i * g i * v i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, hω, mixedCubicCotangentCoefficientWeight_prod B a x i hx]
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

end

end Uniruledness.AbelianCover
