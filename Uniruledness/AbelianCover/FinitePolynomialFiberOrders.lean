import Uniruledness.AbelianCover.FiniteFreeAlgebraQuotientRank
import Uniruledness.AbelianCover.PrimeLocalizationQuotientLength
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The sum of orders above a rational point of the affine line
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable (K S : Type*) [Field K] [CommRing S] [Nontrivial S] [Algebra (Polynomial K) S]
  [Algebra K S] [IsScalarTower K (Polynomial K) S]
  [Module.Finite (Polynomial K) S] [Module.Free (Polynomial K) S] (a : K)

private abbrev t := algebraMap (Polynomial K) S (Polynomial.X - Polynomial.C a)
private abbrev I := (Ideal.span ({Polynomial.X - Polynomial.C a} : Set (Polynomial K))).map (algebraMap (Polynomial K) S)
private abbrev Q := S ⧸ I K S a
private abbrev p (q : PrimeSpectrum (Q K S a)) := q.asIdeal.comap (Ideal.Quotient.mk (I K S a))
local instance preimagePrime (q : PrimeSpectrum (Q K S a)) : (p K S a q).IsPrime :=
  Ideal.IsPrime.comap (Ideal.Quotient.mk (I K S a))
private abbrev L (q : PrimeSpectrum (Q K S a)) := Localization.AtPrime (p K S a q)

set_option maxHeartbeats 8500000 in
/-- For a finite free algebra over a polynomial ring in one variable,
the residue-degree-weighted sum of orders of the parameter at the
primes above any rational point is its free rank. -/
theorem finiteFreePolynomialAlgebra_fiber_order_sum [Fintype (PrimeSpectrum (Q K S a))] :
    (Module.finrank (Polynomial K) S : ℕ∞) =
      ∑ q : PrimeSpectrum (Q K S a), Ring.ord (L K S a q) (algebraMap S (L K S a q) (t K S a)) *
        (Module.finrank K (IsLocalRing.ResidueField (L K S a q)) : ℕ∞) := by
  have hRank : Module.finrank K (Q K S a) = Module.finrank (Polynomial K) S :=
    finiteFreePolynomialAlgebra_quotient_finrank_eq K S a
  have hPos : 0 < Module.finrank K (Q K S a) := hRank.symm ▸ (Module.finrank_pos_iff.mpr ‹Nontrivial S›)
  letI : FiniteDimensional K (Q K S a) := FiniteDimensional.of_finrank_pos hPos
  letI : IsArtinianRing (Q K S a) := IsArtinianRing.of_finite K _
  rw [← hRank,artinianAlgebra_finrank_eq_sum_localLength_mul_residueDegree K (Q K S a)]
  apply Finset.sum_congr rfl
  intro q _
  have hLen := primeLocalizationQuotient_length (I K S a) q.asIdeal
  have hRes := (primeLocalizationQuotient_residueFieldEquiv (I K S a) q.asIdeal K).toLinearEquiv.finrank_eq
  rw [hLen,← hRes]
  have hIdeal : (I K S a).map (algebraMap S (L K S a q)) =
      Ideal.span {algebraMap S (L K S a q) (t K S a)} := by
    unfold I t
    rw [Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
  rw [Ring.ord,← hIdeal]

omit [Module.Free (Polynomial K) S] in
/-- A finite integral algebra dominating the affine line is torsion
free over the principal ideal domain, and hence the same local order
formula holds without a free-module hypothesis. -/
theorem finiteDomainPolynomialAlgebra_fiber_order_sum [IsDomain S]
    (h : Function.Injective (algebraMap (Polynomial K) S)) [Fintype (PrimeSpectrum (Q K S a))] :
    (Module.finrank (Polynomial K) S : ℕ∞) =
      ∑ q : PrimeSpectrum (Q K S a), Ring.ord (L K S a q) (algebraMap S (L K S a q) (t K S a)) *
        (Module.finrank K (IsLocalRing.ResidueField (L K S a q)) : ℕ∞) := by
  letI : Module.Free (Polynomial K) S :=
    Module.free_iff_isTorsionFree.mpr (Module.isTorsionFree_iff_algebraMap_injective.mpr h)
  exact finiteFreePolynomialAlgebra_fiber_order_sum K S a

omit [Module.Free (Polynomial K) S] in
theorem finiteDomainPolynomialAlgebra_fiber_finite [IsDomain S]
    (h : Function.Injective (algebraMap (Polynomial K) S)) :
    Finite (PrimeSpectrum (Q K S a)) := by
  letI : Module.Free (Polynomial K) S :=
    Module.free_iff_isTorsionFree.mpr (Module.isTorsionFree_iff_algebraMap_injective.mpr h)
  have hRank := finiteFreePolynomialAlgebra_quotient_finrank_eq K S a
  have hPos : 0 < Module.finrank K (Q K S a) := hRank.symm ▸ (Module.finrank_pos_iff.mpr ‹Nontrivial S›)
  letI : FiniteDimensional K (Q K S a) := FiniteDimensional.of_finrank_pos hPos
  letI : IsArtinianRing (Q K S a) := IsArtinianRing.of_finite K _
  infer_instance

end

end Uniruledness.AbelianCover
