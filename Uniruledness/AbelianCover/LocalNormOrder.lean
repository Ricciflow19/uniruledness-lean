import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# The local norm order as a weighted sum of prime multiplicities
-/

namespace Uniruledness.AbelianCover

open Module UniqueFactorizationMonoid

section

variable (R S : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R] [IsLocalRing R]
variable [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

variable [Algebra.IsSeparable (FractionRing R) (FractionRing S)]

private theorem normOfMaximalIdeal (P : Ideal S) [P.IsMaximal] :
    Ideal.relNorm R P = IsLocalRing.maximalIdeal R ^ P.inertiaDeg R := by
  have h := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) P
  letI : P.LiesOver (IsLocalRing.maximalIdeal R) := ⟨(IsLocalRing.eq_maximalIdeal h).symm⟩
  exact Ideal.relNorm_eq_pow_of_isMaximal P (IsLocalRing.maximalIdeal R)

private theorem normOfPrimeFactors (F : Multiset (Ideal S)) (h : ∀ P ∈ F, P.IsMaximal) :
    Ideal.relNorm R F.prod =
      IsLocalRing.maximalIdeal R ^ (F.map (fun P => P.inertiaDeg R)).sum := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons P F ih =>
      letI := h P (Multiset.mem_cons_self P F)
      have hF (Q : Ideal S) (hQ : Q ∈ F) : Q.IsMaximal := h Q (Multiset.mem_cons_of_mem hQ)
      rw [Multiset.prod_cons, map_mul, normOfMaximalIdeal R S P, ih hF,
        Multiset.map_cons, Multiset.sum_cons, pow_add]

/-- Over a local Dedekind domain, the exponent of the relative ideal
norm is the sum of inertia degrees of the prime factors, with
repetitions counted. -/
theorem relativeIdealNorm_eq_localPrimePow (I : Ideal S) (hI : I ≠ ⊥) :
    Ideal.relNorm R I =
      IsLocalRing.maximalIdeal R ^ ((normalizedFactors I).map (fun P => P.inertiaDeg R)).sum := by
  have hP (P : Ideal S) (h : P ∈ normalizedFactors I) : P.IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime (ne_zero_of_mem_normalizedFactors h)
      ((Ideal.mem_normalizedFactors_iff hI).mp h).1
  exact (congrArg (Ideal.relNorm R) (Ideal.prod_normalizedFactors_eq_self hI)).symm.trans
    (normOfPrimeFactors R S (normalizedFactors I) hP)

end

section

variable (R S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]
attribute [local instance] FractionRing.liftAlgebra
variable [Algebra.IsSeparable (FractionRing R) (FractionRing S)]

/-- The local order of the integral norm is the sum of the residue
degrees of the prime factors of the principal ideal. -/
theorem integralNorm_order_eq_inertiaSum (x : S) (hx : x ≠ 0) :
    Ring.ord R (Algebra.intNorm R S x) =
      (((normalizedFactors (Ideal.span {x})).map (fun (P : Ideal S) => P.inertiaDeg R)).sum : ℕ) := by
  let I : Ideal S := Ideal.span {x}
  let n := ((normalizedFactors I).map (fun P => P.inertiaDeg R)).sum
  have hI : I ≠ ⊥ := fun h => hx (Ideal.span_singleton_eq_bot.mp h)
  have h := relativeIdealNorm_eq_localPrimePow R S I hI
  change Ideal.relNorm R (Ideal.span {x}) = IsLocalRing.maximalIdeal R ^ n at h
  rw [Ideal.relNorm_singleton] at h
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow] at h
  have hAssoc := (Ideal.span_singleton_eq_span_singleton.mp h)
  change Ring.ord R (Algebra.intNorm R S x) = (n : ℕ)
  rw [Ring.ord_eq_addVal,
    (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hAssoc, ht.addVal_pow]

open scoped BigOperators in
/-- Grouping the prime factors by their support gives the residue-degree
weighted sum of the individual principal ideal multiplicities. -/
theorem integralNorm_order_eq_weightedPrimeCounts (x : S) (hx : x ≠ 0)
    [DecidableEq (Ideal S)] :
    let F := normalizedFactors (Ideal.span {x} : Ideal S)
    Ring.ord R (Algebra.intNorm R S x) =
      ((∑ P ∈ F.toFinset, F.count P * P.inertiaDeg R) : ℕ) := by
  dsimp only
  rw [integralNorm_order_eq_inertiaSum R S x hx] <;>
    simp only [Finset.sum_multiset_map_count, nsmul_eq_mul, Nat.cast_id]

end

end Uniruledness.AbelianCover
