import Mathlib.RingTheory.Localization.LocalizationLocalization
import Uniruledness.AbelianCover.DedekindLocalizationOrder

/-!
# Principal multiplicities compute fraction orders at nonzero primes
-/

namespace Uniruledness.AbelianCover

open IsLocalization UniqueFactorizationMonoid WithZero
open scoped nonZeroDivisors

variable (S L : Type*) [CommRing S] [IsDomain S] [IsDedekindDomain S] [Field L]
variable [Algebra S L] [IsFractionRing S L]
variable (P : Ideal S) [P.IsMaximal]

/-- The integral order in the DVR at a nonzero prime of a Dedekind domain. -/
noncomputable def dedekindPrimeOrder (hP : P ≠ ⊥) (z : L) : ℤ :=
  let R := Localization.AtPrime P
  letI := localizationAlgebraOfSubmonoidLe R L P.primeCompl (nonZeroDivisors S) P.primeCompl_le_nonZeroDivisors
  letI := localization_isScalarTower_of_submonoid_le R L P.primeCompl (nonZeroDivisors S)
    P.primeCompl_le_nonZeroDivisors
  letI := IsFractionRing.isFractionRing_of_isLocalization P.primeCompl R L P.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP R
  Multiplicative.toAdd ((Ring.ordFrac R z).unzeroD 1)

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order of a fraction at a nonzero prime is the difference of
the multiplicities in its numerator and denominator. The fraction
field is the given field of the original Dedekind domain. -/
theorem fractionOrder_atPrime_eq_counts (hP : P ≠ ⊥) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    [DecidableEq (Ideal S)] :
    let R := Localization.AtPrime P
    letI := localizationAlgebraOfSubmonoidLe R L P.primeCompl (nonZeroDivisors S) P.primeCompl_le_nonZeroDivisors
    letI := localization_isScalarTower_of_submonoid_le R L P.primeCompl (nonZeroDivisors S)
      P.primeCompl_le_nonZeroDivisors
    letI := IsFractionRing.isFractionRing_of_isLocalization P.primeCompl R L P.primeCompl_le_nonZeroDivisors
    letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP R
    Ring.ordFrac R (algebraMap S L a / algebraMap S L b) =
      Multiplicative.ofAdd (((normalizedFactors (Ideal.span {a})).count P : ℤ) -
        (normalizedFactors (Ideal.span {b})).count P) := by
  let R := Localization.AtPrime P
  letI := localizationAlgebraOfSubmonoidLe R L P.primeCompl (nonZeroDivisors S) P.primeCompl_le_nonZeroDivisors
  letI := localization_isScalarTower_of_submonoid_le R L P.primeCompl (nonZeroDivisors S)
    P.primeCompl_le_nonZeroDivisors
  letI := IsFractionRing.isFractionRing_of_isLocalization P.primeCompl R L P.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP R
  change Ring.ordFrac R (algebraMap S L a / algebraMap S L b) = _
  have h (x : S) (hx : x ≠ 0) : Ring.ordFrac R (algebraMap S L x) =
      Multiplicative.ofAdd ((normalizedFactors (Ideal.span {x})).count P : ℤ) := by
    rw [IsScalarTower.algebraMap_apply S R L, Ring.ordFrac_eq_ord]
    have hNZ : algebraMap S R x ≠ 0 := fun hz => hx
      (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors (hz.trans (map_zero _).symm))
    exact Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_iff_ne_zero.mpr hNZ)
      (order_atPrime_eq_count_normalizedFactors P hP x hx)
  rw [map_div₀, h a ha, h b hb, ← WithZero.coe_div] <;> rfl

/-- The integral local order is the signed principal multiplicity. -/
theorem dedekindPrimeOrder_eq_counts (hP : P ≠ ⊥) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    [DecidableEq (Ideal S)] :
    dedekindPrimeOrder S L P hP (algebraMap S L a / algebraMap S L b) =
      ((normalizedFactors (Ideal.span {a})).count P : ℤ) - (normalizedFactors (Ideal.span {b})).count P := by
  exact congrArg (fun t : ℤᵐ⁰ => Multiplicative.toAdd (t.unzeroD 1))
    (fractionOrder_atPrime_eq_counts S L P hP a b ha hb)

end Uniruledness.AbelianCover
