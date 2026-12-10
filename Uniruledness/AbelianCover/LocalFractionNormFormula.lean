import Uniruledness.AbelianCover.PrimeWeightedPrincipalOrder
import Uniruledness.AbelianCover.PrimeFractionOrder

/-!
# The norm order as the residue-weighted sum of the local orders of a fraction
-/

namespace Uniruledness.AbelianCover

open IsLocalRing Module WithZero
open scoped BigOperators nonZeroDivisors

variable (R S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

variable [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
variable (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
variable [Algebra R L] [IsScalarTower R F L] [IsScalarTower R S L]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the specified fraction fields the order of a nonzero field norm
is the sum of the local orders at primes over the closed point, weighted
by their residue extension degrees. -/
theorem norm_order_eq_finsum_localOrders (z : L) (hz : z ≠ 0) :
    Multiplicative.toAdd ((Ring.ordFrac R (Algebra.norm F z)).unzeroD 1) =
      ∑ᶠ P : (maximalIdeal R).primesOver S,
        dedekindPrimeOrder S L P.1
          (Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.maximalIdeal R).ne_bot P.2) z *
        P.1.inertiaDeg R := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective S z
  have ha : a ≠ 0 := fun h => hz (by simp [h])
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  rw [fractionNorm_order_eq_weightedPrimeCounts_over R S F L a b ha hb₀]
  change (relativePrincipalMultiplicity R S a : ℤ) - relativePrincipalMultiplicity R S b = _
  rw [relativePrincipalMultiplicity_sub_eq_finsum_primesOver R S a b ha hb₀,
    ← finsum_set_coe_eq_finsum_mem]
  apply finsum_congr
  intro P
  rw [dedekindPrimeOrder_eq_counts S L P.1 _ a b ha hb₀]

end Uniruledness.AbelianCover
