import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Prime multiplicity as the order in a localization of a Dedekind domain
-/

namespace Uniruledness.AbelianCover

open UniqueFactorizationMonoid

variable {S : Type*} [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable (P : Ideal S) [P.IsMaximal]

private theorem mapOtherMaximalIdeal (Q : Ideal S) [Q.IsMaximal] (hQP : Q ≠ P) :
    Q.map (algebraMap S (Localization.AtPrime P)) = ⊤ := by
  have hn : ¬ Q ≤ P := fun h => hQP
    ((IsCoatom.le_iff_eq (Ideal.isMaximal_def.mp (show Q.IsMaximal from inferInstance))
      (Ideal.IsMaximal.ne_top (show P.IsMaximal from inferInstance))).mp h).symm
  obtain ⟨x, hQ, hP⟩ := Set.not_subset.mp (show ¬ (Q : Set S) ⊆ (P : Set S) from hn)
  let y : P.primeCompl := ⟨x, Ideal.mem_primeCompl_iff.mpr hP⟩
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hQ)
    (IsLocalization.map_units (Localization.AtPrime P) y)

private theorem mapFactorProduct [DecidableEq (Ideal S)] (F : Multiset (Ideal S))
    (h : ∀ Q ∈ F, Q.IsMaximal) :
    F.prod.map (algebraMap S (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ F.count P := by
  induction F using Multiset.induction_on with
  | empty => simp [Ideal.map_top]
  | cons Q F ih =>
      letI := h Q (Multiset.mem_cons_self Q F)
      have hF (T : Ideal S) (hT : T ∈ F) : T.IsMaximal := h T (Multiset.mem_cons_of_mem hT)
      rw [Multiset.prod_cons, Ideal.map_mul, ih hF]
      by_cases hQP : Q = P
      · subst Q
        rw [Localization.AtPrime.map_eq_maximalIdeal, Multiset.count_cons_self, pow_succ']
      · simp only [mapOtherMaximalIdeal P Q hQP, Multiset.count_cons_of_ne (Ne.symm hQP),
          ← Ideal.one_eq_top, one_mul]

/-- On the localization at a nonzero maximal ideal, the order of an
element is the multiplicity of that prime in its principal ideal. -/
theorem order_atPrime_eq_count_normalizedFactors (hP : P ≠ ⊥) (x : S) (hx : x ≠ 0)
    [DecidableEq (Ideal S)] :
    Ring.ord (Localization.AtPrime P) (algebraMap S (Localization.AtPrime P) x) =
      ((normalizedFactors (Ideal.span {x} : Ideal S)).count P : ℕ) := by
  let R := Localization.AtPrime P
  letI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP R
  let I : Ideal S := Ideal.span {x}
  let F := normalizedFactors I
  let n := F.count P
  have hI : I ≠ ⊥ := fun h => hx (Ideal.span_singleton_eq_bot.mp h)
  have hF (Q : Ideal S) (h : Q ∈ F) : Q.IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime (ne_zero_of_mem_normalizedFactors h)
      ((Ideal.mem_normalizedFactors_iff hI).mp h).1
  have h := mapFactorProduct P F hF
  rw [show F.prod = I from Ideal.prod_normalizedFactors_eq_self hI] at h
  change (Ideal.span {x} : Ideal S).map (algebraMap S R) = IsLocalRing.maximalIdeal R ^ n at h
  rw [Ideal.map_span, Set.image_singleton] at h
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow] at h
  change Ring.ord R (algebraMap S R x) = (n : ℕ)
  rw [Ring.ord_eq_addVal,
    (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr (Ideal.span_singleton_eq_span_singleton.mp h),
    ht.addVal_pow]

end Uniruledness.AbelianCover
