import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Laurent coefficient quotient for wall cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open LaurentPolynomial
open scoped BigOperators

noncomputable section

variable (K : Type*) [Field K]

/-- Coefficients of regular differentials in the left affine coordinate. -/
def wallLaurentCotangentLeft : Submodule K (LaurentPolynomial K) :=
  Submodule.span K (Set.range fun n : ℕ => T (n : ℤ))

/-- Coefficients of regular differentials from the inverse affine
coordinate after converting its differential to the left frame. -/
def wallLaurentCotangentRight : Submodule K (LaurentPolynomial K) :=
  Submodule.span K (Set.range fun n : ℕ => T (-(n : ℤ) - 2))

/-- Read the coefficient of the logarithmic differential in the
Laurent coordinate frame. -/
def wallLaurentPoleCoefficient : LaurentPolynomial K →ₗ[K] K :=
  (Finsupp.lapply (-1 : ℤ)).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

set_option maxHeartbeats 3900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Laurent coefficient except that at exponent minus one is
accounted for by one of the two affine regularity conditions. -/
theorem wallLaurentPoleCoefficient_ker :
    (wallLaurentPoleCoefficient K).ker =
      wallLaurentCotangentLeft K ⊔ wallLaurentCotangentRight K := by
  classical
  let L := wallLaurentCotangentLeft K
  let R := wallLaurentCotangentRight K
  have hMonomial (n : ℤ) (hn : n ≠ -1) : T n ∈ (wallLaurentPoleCoefficient K).ker := by
    rw [LinearMap.mem_ker]
    change (T n : LaurentPolynomial K).coeff (-1 : ℤ) = 0
    simp only [T_apply, if_neg hn]
  apply le_antisymm
  · intro p hp
    have hp' : p.coeff (-1 : ℤ) = 0 := hp
    have hSum : (∑ n ∈ p.coeff.support, p.coeff n • (T n : LaurentPolynomial K)) = p := by
      apply AddMonoidAlgebra.ext
      rw [AddMonoidAlgebra.coeff_sum]
      simp only [T, AddMonoidAlgebra.smul_single', smul_eq_mul, mul_one,
        AddMonoidAlgebra.coeff_single]
      exact Finsupp.sum_single p.coeff
    rw [← hSum]
    refine Submodule.sum_mem _ (fun n hn => Submodule.smul_mem _ _ ?_)
    have hne : n ≠ -1 := by
      intro he
      exact (Finsupp.mem_support_iff.mp hn) (by simpa only [he] using hp')
    by_cases hPos : 0 ≤ n
    · have hN : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hPos
      exact (le_sup_left : L ≤ L ⊔ R) (Submodule.subset_span ⟨n.toNat, congrArg T hN⟩)
    · let m := (-n - 2).toNat
      have hN : -(m : ℤ) - 2 = n := by
        dsimp [m]
        omega
      exact (le_sup_right : R ≤ L ⊔ R) (Submodule.subset_span ⟨m, congrArg T hN⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact hMonomial n (by omega)
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact hMonomial (-(n : ℤ) - 2) (by omega)

/-- The Laurent coefficient quotient modulo the two regular charts is
one-dimensional, with coordinate the logarithmic coefficient. -/
def wallLaurentCotangentQuotientEquiv :
    (LaurentPolynomial K ⧸ (wallLaurentCotangentLeft K ⊔ wallLaurentCotangentRight K)) ≃ₗ[K] K := by
  rw [← wallLaurentPoleCoefficient_ker]
  refine (wallLaurentPoleCoefficient K).quotKerEquivOfSurjective ?_
  intro a
  refine ⟨AddMonoidAlgebra.single (-1 : ℤ) a, ?_⟩
  change (AddMonoidAlgebra.single (-1 : ℤ) a).coeff (-1 : ℤ) = a
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

end

end Uniruledness.AbelianCover
