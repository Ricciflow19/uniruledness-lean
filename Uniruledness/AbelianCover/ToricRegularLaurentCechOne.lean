import Uniruledness.AbelianCover.ToricRegularLaurentCechWeights

/-!
# Summable regular primitives outside the constant Laurent weight
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable {E : Type*} [NormedAddCommGroup E]

/-- Every nonconstant Laurent term of a regular cotangent cocycle
has a regular primitive and the collection of primitives is normally
summable. Only the constant edge term remains. -/
theorem toricRegularLaurentCechOne_exact_off_zero
    (residue : Fin 6 → E →+ ℂ) (e : Ray ≃ Ray) (k : ℤ) (hk : 0 ≤ k)
    (b : MaximalChart → MaximalChart → Ray → E)
    (hSum : ∀ i j, ToricLaurentNormallySummable (b i j ∘ e))
    (hCocycle : ∀ i j l m, b i l m = b i j m + b j l m)
    (hZero : ∀ i j m, {i, j} ∈ excludedCechFaces (negativeHBadRays k m) → b i j m = 0)
    (hResidue : ∀ i j a m, a ∈ cechCommonRays {i, j} →
      rayPairing a (toricLaurentExponent m) + liftCoordinates ⟨0, 0, -k⟩ a = 0 →
        residue a (b i j m) = 0) :
    ∃ p : MaximalChart → Ray → E,
      (∀ i, ToricLaurentNormallySummable (p i ∘ e)) ∧
      (∀ i m, {i} ∈ excludedCechFaces (negativeHBadRays k m) → p i m = 0) ∧
      (∀ i a m, a ∈ chartFacets i →
        rayPairing a (toricLaurentExponent m) + liftCoordinates ⟨0, 0, -k⟩ a = 0 →
          residue a (p i m) = 0) ∧
      ∀ i j m, b i j m = (if m = ⟨0, 0, 0⟩ then b i j m else 0) + (p j m - p i m) := by
  classical
  obtain ⟨q, hNorm, hSupport, hD⟩ :=
    nonpositiveH_toricSummableLaurentCechOne_exact_reindex e k hk b hSum hCocycle hZero
  let p := fun i m => if m = ⟨0, 0, 0⟩ then 0 else q i m
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i r hr
    apply (hNorm i r hr).of_nonneg_of_le
      (fun m => mul_nonneg (norm_nonneg _) (toricLaurentRadiusWeight_nonneg hr m))
    intro m
    by_cases hm : e m = ⟨0, 0, 0⟩
    · simpa [p, hm] using mul_nonneg (norm_nonneg (q i (e m))) (toricLaurentRadiusWeight_nonneg hr m)
    · simp [p, hm]
  · intro i m hm
    simp [p, hSupport i m hm]
  · intro i a m ha h
    by_cases hm : m = ⟨0, 0, 0⟩
    · simp [p, hm]
    · rw [show p i m = q i m from if_neg hm]
      exact toricRegularLaurentCechPrimitive_zero_residue residue k hk m hm (fun j l => b j l m)
        (fun j => q j m) (fun j l => hD j l m) (fun j => hSupport j m)
        (fun j l a ha h => hResidue j l a m ha h) i a ha h
  · intro i j m
    by_cases hm : m = ⟨0, 0, 0⟩
    · simp [p, hm]
    · simpa [p, hm] using hD i j m

end Uniruledness.AbelianCover
