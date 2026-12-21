import Uniruledness.AbelianCover.FiniteBirationalAlgebraLength
import Uniruledness.AbelianCover.LocalAlgebraFiniteLengthDimension
import Uniruledness.AbelianCover.ArtinianAlgebraLocalLength
import Uniruledness.AbelianCover.PrimeLocalizationQuotientLength

/-!
# Residue-degree-weighted orders under finite birational extensions
-/

namespace Uniruledness.AbelianCover

noncomputable section

open scoped BigOperators

variable (K R S F : Type*) [Field K] [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [CommRing S] [IsDomain S] [Field F]
  [Algebra R S] [Module.Finite R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
  [IsFractionRing R F] [IsFractionRing S F]
  [Algebra K R] [Algebra K S] [IsScalarTower K R S]
  [FiniteDimensional K (IsLocalRing.ResidueField R)] (a : R)

private abbrev I := Ideal.span {algebraMap R S a}
private abbrev Q := S ⧸ I R S a
private abbrev p (q : PrimeSpectrum (Q R S a)) := q.asIdeal.comap (Ideal.Quotient.mk (I R S a))
local instance birationalPreimagePrime (q : PrimeSpectrum (Q R S a)) : (p R S a q).IsPrime :=
  Ideal.IsPrime.comap (Ideal.Quotient.mk (I R S a))
private abbrev L (q : PrimeSpectrum (Q R S a)) := Localization.AtPrime (p R S a q)

include F in
/-- The principal quotient of a finite birational algebra is
finite-dimensional over the ground field if the base local ring
has finite residue degree. -/
theorem finiteBirationalAlgebra_principalQuotient_finiteDimensional (ha : a ≠ 0) :
    FiniteDimensional K (Q R S a) := by
  have hlen : Module.length R (Q R S a) ≠ ⊤ := by
    rw [← finiteBirationalAlgebra_principal_quotient_length R S F a ha]
    exact Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  exact localAlgebra_finiteDimensional_of_finiteLength K R (Q R S a)
    (Module.length_ne_top_iff.mp hlen)

include F K in
/-- There are only finitely many local branches above the principal
zero locus of a nonzero germ. -/
theorem finiteBirationalAlgebra_principalQuotient_finite (ha : a ≠ 0) :
    Finite (PrimeSpectrum (Q R S a)) := by
  letI := finiteBirationalAlgebra_principalQuotient_finiteDimensional K R S F a ha
  letI : IsArtinianRing (Q R S a) := IsArtinianRing.of_finite K _
  infer_instance

include F in
set_option maxHeartbeats 6000000 in
/-- The weighted order in a one-dimensional local domain equals the
sum of weighted orders at the branches of any finite birational
extension, with residue degrees taken over the same ground field. -/
theorem finiteBirationalAlgebra_weighted_order_sum (ha : a ≠ 0)
    [Fintype (PrimeSpectrum (Q R S a))] :
    Ring.ord R a * (Module.finrank K (IsLocalRing.ResidueField R) : ℕ∞) =
      ∑ q : PrimeSpectrum (Q R S a), Ring.ord (L R S a q)
          (algebraMap S (L R S a q) (algebraMap R S a)) *
        (Module.finrank K (IsLocalRing.ResidueField (L R S a q)) : ℕ∞) := by
  letI := finiteBirationalAlgebra_principalQuotient_finiteDimensional K R S F a ha
  letI : IsArtinianRing (Q R S a) := IsArtinianRing.of_finite K _
  have hlen := localAlgebra_finrank_eq_length_mul_residueDegree K R (Q R S a)
  rw [finiteBirationalAlgebra_principal_quotient_length R S F a ha, ← hlen,
    artinianAlgebra_finrank_eq_sum_localLength_mul_residueDegree K (Q R S a)]
  apply Finset.sum_congr rfl
  intro q _
  have hLen := primeLocalizationQuotient_length (I R S a) q.asIdeal
  have hRes := (primeLocalizationQuotient_residueFieldEquiv (I R S a) q.asIdeal K).toLinearEquiv.finrank_eq
  rw [hLen, ← hRes]
  have hIdeal : (I R S a).map (algebraMap S (L R S a q)) =
      Ideal.span {algebraMap S (L R S a q) (algebraMap R S a)} := by
    unfold I
    rw [Ideal.map_span, Set.image_singleton]
  rw [Ring.ord, ← hIdeal]

end

end Uniruledness.AbelianCover
