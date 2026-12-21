import Uniruledness.AbelianCover.FiniteBirationalWeightedOrders
import Uniruledness.AbelianCover.PolynomialFiberPrimeSums
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Orders over a closed point under a finite birational extension
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators
open IsLocalRing

noncomputable section

variable {R S : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Ring.DimensionLEOne R]
  [CommRing S] [Algebra R S]

/-- In a one-dimensional local domain, the primes in a nonzero
nonunit's principal fiber are exactly the primes above the closed point. -/
def nonunitPrincipalQuotientPrimesOverEquiv (a : R) (ha : a ≠ 0)
    (ham : a ∈ maximalIdeal R) :
    PrimeSpectrum (S ⧸ Ideal.span {algebraMap R S a}) ≃ (maximalIdeal R).primesOver S := by
  let I := Ideal.span {algebraMap R S a}
  let E := principalQuotientPrimeEquiv (algebraMap R S a) I rfl
  let e : {p : PrimeSpectrum S // algebraMap R S a ∈ p.asIdeal} ≃ (maximalIdeal R).primesOver S :=
    { toFun := fun p => by
        letI : p.val.asIdeal.IsPrime := p.val.isPrime
        have hm : a ∈ Ideal.under R p.val.asIdeal := p.property
        have hn : Ideal.under R p.val.asIdeal ≠ ⊥ := fun h => ha (Ideal.mem_bot.mp (h ▸ hm))
        have hmax := IsLocalRing.eq_maximalIdeal ((Ideal.IsPrime.under R p.val.asIdeal).isMaximal hn)
        exact ⟨p.val.asIdeal,p.val.isPrime,⟨hmax.symm⟩⟩
      invFun := fun P => by
        letI : P.val.LiesOver (maximalIdeal R) := P.property.2
        have hm : a ∈ Ideal.under R P.val := Ideal.LiesOver.over (P := P.val) (p := maximalIdeal R) ▸ ham
        exact ⟨⟨P.val,P.property.1⟩,hm⟩
      left_inv := fun p => Subtype.ext (PrimeSpectrum.ext rfl)
      right_inv := fun P => Subtype.ext rfl }
  exact E.trans e

variable (K F : Type*) [Field K] [IsAlgClosed K] [IsNoetherianRing R]
  [Ring.KrullDimLE 1 R] [IsDomain S] [Field F] [Module.Finite R S]
  [Algebra R F] [Algebra S F] [IsScalarTower R S F] [IsFractionRing R F] [IsFractionRing S F]
  [Algebra K R] [Algebra K S] [IsScalarTower K R S]
  [FiniteDimensional K (IsLocalRing.ResidueField R)]

private theorem algClosed_finrank_one (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] :
    Module.finrank K L = 1 := by
  let e := LinearEquiv.ofBijective (Algebra.linearMap K L) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact e.finrank_eq.symm.trans (Module.finrank_self K)

local instance branchPrime (P : (maximalIdeal R).primesOver S) : P.val.IsPrime := P.property.1

set_option maxHeartbeats 7000000 in
include K F in
/-- Over an algebraically closed field the weighted local birational
formula reduces to the sum of orders over the branches above the
closed point. -/
theorem finiteBirationalAlgebra_unweighted_orders_over_closedPoint
    (a : R) (ha : a ≠ 0) [Fintype ((maximalIdeal R).primesOver S)] :
    Ring.ord R a =
      ∑ P : (maximalIdeal R).primesOver S,
        Ring.ord (Localization.AtPrime P.val)
          (algebraMap S (Localization.AtPrime P.val) (algebraMap R S a)) := by
  classical
  by_cases hUnit : IsUnit a
  · rw [Ring.ord_of_isUnit hUnit]
    symm
    apply Finset.sum_eq_zero
    intro P _
    exact Ring.ord_of_isUnit ((hUnit.map (algebraMap R S)).map (algebraMap S _))
  have ham : a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hUnit
  let I := Ideal.span {algebraMap R S a}
  let Q := S ⧸ I
  let e := nonunitPrincipalQuotientPrimesOverEquiv (S := S) a ha ham
  letI : Finite (PrimeSpectrum Q) := finiteBirationalAlgebra_principalQuotient_finite K R S F a ha
  letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
  letI : FiniteDimensional K Q := finiteBirationalAlgebra_principalQuotient_finiteDimensional K R S F a ha
  letI : IsArtinianRing Q := IsArtinianRing.of_finite K _
  have H := finiteBirationalAlgebra_weighted_order_sum K R S F a ha
  rw [algClosed_finrank_one K (ResidueField R), Nat.cast_one, mul_one] at H
  rw [H, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  let qLoc := Localization.AtPrime q.asIdeal
  let P := q.asIdeal.comap (Ideal.Quotient.mk I)
  letI : P.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I)
  let PL := Localization.AtPrime P
  have hs : Function.Surjective (algebraMap Q qLoc) :=
    IsArtinianRing.localization_surjective q.asIdeal.primeCompl qLoc
  letI : FiniteDimensional K qLoc := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom K Q qLoc).toLinearMap hs
  letI : FiniteDimensional K (ResidueField qLoc) := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom K qLoc (ResidueField qLoc)).toLinearMap residue_surjective
  have hres := (primeLocalizationQuotient_residueFieldEquiv I q.asIdeal K).toLinearEquiv.finrank_eq
  have h1 : Module.finrank K (ResidueField PL) = 1 :=
    hres.trans (algClosed_finrank_one K (ResidueField qLoc))
  change Ring.ord PL (algebraMap S PL (algebraMap R S a)) *
      (Module.finrank K (ResidueField PL) : ℕ∞) =
    Ring.ord (Localization.AtPrime (e q).val)
      (algebraMap S (Localization.AtPrime (e q).val) (algebraMap R S a))
  rw [h1, Nat.cast_one, mul_one]
  rfl

include K F in
/-- The same branch formula expressed as a sum of finite natural lengths. -/
theorem finiteBirationalAlgebra_unweighted_orders_over_closedPoint_nat
    (a : R) (ha : a ≠ 0) [Fintype ((maximalIdeal R).primesOver S)] :
    (Ring.ord R a).toNat =
      ∑ P : (maximalIdeal R).primesOver S,
        (Ring.ord (Localization.AtPrime P.val)
          (algebraMap S (Localization.AtPrime P.val) (algebraMap R S a))).toNat := by
  classical
  let t (P : (maximalIdeal R).primesOver S) :=
    Ring.ord (Localization.AtPrime P.val)
      (algebraMap S (Localization.AtPrime P.val) (algebraMap R S a))
  have H : Ring.ord R a = ∑ P, t P :=
    finiteBirationalAlgebra_unweighted_orders_over_closedPoint K F a ha
  have hfinR : Ring.ord R a ≠ ⊤ := Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  have hfinP (P : (maximalIdeal R).primesOver S) : t P ≠ ⊤ :=
    ne_top_of_le_ne_top hfinR (H.symm ▸ Finset.single_le_sum (f := t)
      (fun _ _ => bot_le) (Finset.mem_univ P))
  have hsum : ((∑ P, (t P).toNat : ℕ) : ℕ∞) = ∑ P, t P := by
    push_cast
    exact Finset.sum_congr rfl (fun P _ => ENat.natCast_toNat (hfinP P))
  exact_mod_cast (ENat.natCast_toNat hfinR).trans (H.trans hsum.symm)

end

end Uniruledness.AbelianCover
