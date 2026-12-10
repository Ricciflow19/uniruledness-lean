import Uniruledness.AbelianCover.FractionNormOrder

/-!
# Relative principal multiplicities summed over the primes of the closed fiber
-/

namespace Uniruledness.AbelianCover

open UniqueFactorizationMonoid IsLocalRing
open scoped BigOperators

noncomputable section

variable (R S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable [Algebra R S] [Module.Finite R S] [DecidableEq (Ideal S)]

/-- The multiplicity weighted by the residue degree at a single prime. -/
def principalWeightedMultiplicity (x : S) (P : Ideal S) : ℤ :=
  ((normalizedFactors (Ideal.span {x} : Ideal S)).count P : ℤ) * P.inertiaDeg R

private theorem principalWeightedMultiplicity_support (x : S) :
    Function.support (principalWeightedMultiplicity R S x) ⊆
      (normalizedFactors (Ideal.span {x} : Ideal S)).toFinset := by
  intro P hP
  contrapose! hP
  have h : P ∉ normalizedFactors (Ideal.span {x} : Ideal S) :=
    fun hm => hP (Multiset.mem_toFinset.mpr hm)
  exact Function.notMem_support.mpr (by simp [principalWeightedMultiplicity, Multiset.count_eq_zero.mpr h])

/-- All primes contributing to the weighted principal multiplicity lie
over the maximal ideal of the discrete valuation ring. -/
theorem relativePrincipalMultiplicity_eq_finsum_primesOver (x : S) (hx : x ≠ 0) :
    (relativePrincipalMultiplicity R S x : ℤ) =
      ∑ᶠ P ∈ (maximalIdeal R).primesOver S, principalWeightedMultiplicity R S x P := by
  let I : Ideal S := Ideal.span {x}
  let T := (normalizedFactors I).toFinset
  let E := (maximalIdeal R).primesOver S
  have hI : I ≠ ⊥ := fun h => hx (Ideal.span_singleton_eq_bot.mp h)
  have hT : (T : Set (Ideal S)) ⊆ E := by
    intro P hP
    have hp : P ∈ normalizedFactors I := Multiset.mem_toFinset.mp hP
    letI : P.IsPrime := ((Ideal.mem_normalizedFactors_iff hI).mp hp).1
    letI : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (ne_zero_of_mem_normalizedFactors hp) inferInstance
    have h := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) P
    exact ⟨inferInstance, ⟨(IsLocalRing.eq_maximalIdeal h).symm⟩⟩
  change (relativePrincipalMultiplicity R S x : ℤ) = ∑ᶠ P ∈ E, principalWeightedMultiplicity R S x P
  rw [finsum_mem_def]
  have hSupp : Function.support (E.indicator (principalWeightedMultiplicity R S x)) ⊆ T := by
    intro P hP
    apply principalWeightedMultiplicity_support R S x
    intro h
    apply hP
    simp [h]
  rw [finsum_eq_sum_of_support_subset _ hSupp]
  simp only [relativePrincipalMultiplicity, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Set.indicator_of_mem (hT hP)] <;> rfl

private theorem principalWeightedMultiplicity_indicator_finite (E : Set (Ideal S)) (a : S) :
    (Function.support (E.indicator (principalWeightedMultiplicity R S a))).Finite := by
  apply (Finset.finite_toSet (normalizedFactors (Ideal.span {a} : Ideal S)).toFinset).subset
  intro P hP
  apply principalWeightedMultiplicity_support R S a
  intro h
  apply hP
  simp [h]

/-- The difference of the two principal multiplicities is the
weighted sum of the differences at points of the closed fiber. -/
theorem relativePrincipalMultiplicity_sub_eq_finsum_primesOver (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    (relativePrincipalMultiplicity R S a : ℤ) - relativePrincipalMultiplicity R S b =
      ∑ᶠ P ∈ (maximalIdeal R).primesOver S,
        (((normalizedFactors (Ideal.span {a})).count P : ℤ) -
          (normalizedFactors (Ideal.span {b})).count P) * P.inertiaDeg R := by
  let E := (maximalIdeal R).primesOver S
  change (relativePrincipalMultiplicity R S a : ℤ) - relativePrincipalMultiplicity R S b =
    ∑ᶠ P ∈ E, (((normalizedFactors (Ideal.span {a})).count P : ℤ) -
      (normalizedFactors (Ideal.span {b})).count P) * P.inertiaDeg R
  rw [relativePrincipalMultiplicity_eq_finsum_primesOver R S a ha,
    relativePrincipalMultiplicity_eq_finsum_primesOver R S b hb]
  simp only [finsum_mem_def]
  rw [← finsum_sub_distrib (principalWeightedMultiplicity_indicator_finite R S E a)
    (principalWeightedMultiplicity_indicator_finite R S E b)]
  apply finsum_congr
  intro P
  by_cases hP : P ∈ E <;> simp [hP, principalWeightedMultiplicity, sub_mul]

end

end Uniruledness.AbelianCover
