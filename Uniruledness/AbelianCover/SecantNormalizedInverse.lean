import Uniruledness.AbelianCover.BranchScrollAffineSecantDomain

/-!
# Recovering the two secant parameters from the normalized branch roots
-/

namespace Uniruledness.AbelianCover

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients of the decomposition are linear in the point. -/
theorem fermatSecantDecomposition_smul (ξ c : K) (w : Fin 4 → K) :
    let d := fermatSecantDecomposition ξ w
    fermatSecantDecomposition ξ (c • w) = (c * d.1, c * d.2.1, c * d.2.2.1, c * d.2.2.2) := by
  simp only [fermatSecantDecomposition, Pi.smul_apply, smul_eq_mul]
  simp only [← mul_add, mul_div_assoc, ← mul_sub]

/-- The ratios used to invert the secant construction are invariant under
nonzero rescaling of all four coordinates. -/
theorem fermatSecantDecomposition_ratios_smul (ξ : K) {c : K} (hc : c ≠ 0) (w : Fin 4 → K) :
    let d := fermatSecantDecomposition ξ w
    let e := fermatSecantDecomposition ξ (c • w)
    (e.2.1 / e.1, e.2.2.2 / e.2.2.1) = (d.2.1 / d.1, d.2.2.2 / d.2.2.1) := by
  dsimp only
  rw [fermatSecantDecomposition_smul]
  simp only [mul_div_mul_left _ _ hc]

/-- After diagonal rescaling and normalizing by the fourth coordinate,
the two parameters can still be recovered from the three branch roots. -/
theorem branchScrollAffineSecant_normalizedInverse (r : Fin 4 → K) (hr : ∀ i, r i ≠ 0)
    {ξ : K} (hξ : ξ ≠ 1) (a b : K)
    (hR : cubicSecantRight (fermatFirstLine 1 a) (fermatSecondLine ξ 1 b) ≠ 0)
    (hL : cubicSecantLeft (fermatFirstLine 1 a) (fermatSecondLine ξ 1 b) ≠ 0)
    (h₃ : branchScrollAffineSecant r ξ a b 3 ≠ 0) :
    let w := branchScrollAffineSecant r ξ a b
    let v : Fin 4 → K := Fin.lastCases 1 (fun i : Fin 3 => w i.castSucc / w 3)
    let d := fermatSecantDecomposition ξ (fun i => r i * v i)
    (d.2.1 / d.1, d.2.2.2 / d.2.2.1) = (a, b) := by
  let w := branchScrollAffineSecant r ξ a b
  let v : Fin 4 → K := Fin.lastCases 1 (fun i : Fin 3 => w i.castSucc / w 3)
  let u := fermatAffineSecant ξ a b
  have hv (i : Fin 4) : v i = w i / w 3 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.lastCases 1 (fun j : Fin 3 => w j.castSucc / w 3) (Fin.last 3) = w 3 / w 3
      rw [Fin.lastCases_last, div_self h₃]
    · simp only [v, Fin.lastCases_castSucc]
  have hScale : (fun i => r i * v i) = (w 3)⁻¹ • u := by
    funext i
    rw [hv]
    change r i * ((u i / r i) / w 3) = (w 3)⁻¹ * u i
    rw [← mul_div_assoc, mul_comm (r i), div_mul_cancel₀ _ (hr i), div_eq_mul_inv, mul_comm]
  change (let d := fermatSecantDecomposition ξ (fun i => r i * v i)
    (d.2.1 / d.1, d.2.2.2 / d.2.2.1)) = (a, b)
  rw [hScale, fermatSecantDecomposition_ratios_smul ξ (inv_ne_zero h₃) u]
  exact Prod.ext (fermatAffineSecant_inverse hξ a b hR hL).1
    (fermatAffineSecant_inverse hξ a b hR hL).2

end Uniruledness.AbelianCover
