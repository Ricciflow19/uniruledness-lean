import Uniruledness.AbelianCover.MixedCubicCotangentLogFrame
import Uniruledness.AbelianCover.AnalyticCubicDifferential

/-!
# Base logarithmic covectors in a mixed cubic chart
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- In adapted base coordinates, a nontrivial branch weight permits one
factor of the corresponding base coordinate in the denominator. -/
def mixedCubicBaseLogCoefficient (B : Finset (Fin 3)) (a : Fin 3 → Fin 3)
    (z g : V) (i : Fin 3) : ℂ :=
  if i ∈ B then if a i = 0 then g i / 3 else g i / (3 * z i) else g i

/-- The base covector represented by the regular or logarithmic
coefficients in the adapted cubic coordinates. -/
def mixedCubicBaseLogCovector (B : Finset (Fin 3)) (a : Fin 3 → Fin 3)
    (z g : V) : V →L[ℂ] ℂ :=
  ∑ i, mixedCubicBaseLogCoefficient B a z g i • ContinuousLinearMap.proj i

@[simp]
theorem mixedCubicBaseLogCovector_apply (B : Finset (Fin 3)) (a : Fin 3 → Fin 3)
    (z g v : V) :
    mixedCubicBaseLogCovector B a z g v = ∑ i, mixedCubicBaseLogCoefficient B a z g i * v i := by
  simp [mixedCubicBaseLogCovector, smul_eq_mul]

set_option maxHeartbeats 6500000 in
/-- The mixed coefficient descent is precisely the pullback of the
base logarithmic covector multiplied by the character monomial. -/
theorem mixedCubicCotangent_eq_smul_baseLogCovector
    (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (x g : V) (ω : V →L[ℂ] ℂ)
    (hx : ∀ j ∈ B, x j ≠ 0)
    (hω : ∀ i, ω (Pi.single i 1) =
      (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight a i j : ℕ)) * g i) :
    ω = (∏ j ∈ B, x j ^ (a j : ℕ)) •
      (mixedCubicBaseLogCovector B a (mixedCubicBaseCoordinates B x) g).comp
        (fderiv ℂ (mixedCubicBaseCoordinates B) x) := by
  ext v
  rw [mixedCubicCotangent_apply_logFrame B a x g ω hx hω]
  change _ = (∏ j ∈ B, x j ^ (a j : ℕ)) *
    mixedCubicBaseLogCovector B a (mixedCubicBaseCoordinates B x) g
      (fderiv ℂ (mixedCubicBaseCoordinates B) x v)
  rw [mixedCubicBaseLogCovector_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mixedCubicBaseCoordinates_fderiv_apply]
  by_cases hi : i ∈ B
  · by_cases ha : a i = 0
    · simp only [mixedCubicCotangentFrameMultiplier, mixedCubicBaseLogCoefficient, hi, ha, ↓reduceIte]
      ring
    · simp only [mixedCubicCotangentFrameMultiplier, mixedCubicBaseLogCoefficient,
        mixedCubicBaseCoordinates, hi, ha, ↓reduceIte]
      field_simp [hx i hi]
  · simp [mixedCubicCotangentFrameMultiplier, mixedCubicBaseLogCoefficient, hi]

end

end Uniruledness.AbelianCover
