import Uniruledness.AbelianCover.FinitePolynomialFiberOrders
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Local order sums indexed by actual affine fiber primes
-/

namespace Uniruledness.AbelianCover

noncomputable section

open scoped BigOperators

/-- The points of a principal quotient are the primes containing its
defining element. -/
def principalQuotientPrimeEquiv {R : Type*} [CommRing R] (r : R) (I : Ideal R)
    (hI : I = Ideal.span {r}) :
    PrimeSpectrum (R ⧸ I) ≃ {p : PrimeSpectrum R // r ∈ p.asIdeal} := by
  let q := Ideal.Quotient.mk I
  let f : PrimeSpectrum (R ⧸ I) → {p : PrimeSpectrum R // r ∈ p.asIdeal} :=
    fun p => ⟨PrimeSpectrum.comap q p, by
      change q r ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm ▸ Ideal.subset_span (Set.mem_singleton r))]
      exact p.asIdeal.zero_mem⟩
  apply Equiv.ofBijective f
  refine ⟨?_, ?_⟩
  · intro p p' h
    exact PrimeSpectrum.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
      (congrArg Subtype.val h)
  · intro p
    have hp : I ≤ p.val.asIdeal := hI.symm ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr p.property)
    have hker : RingHom.ker q = I := by
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem
    have hr : p.val ∈ Set.range (PrimeSpectrum.comap q) := by
      rw [PrimeSpectrum.mem_range_comap_iff, Ideal.comap_map_of_surjective' q
        Ideal.Quotient.mk_surjective, hker, sup_eq_left.mpr hp]
    obtain ⟨v, hv⟩ := hr
    exact ⟨v, Subtype.ext hv⟩

variable (K S : Type*) [Field K] [CommRing S] [IsDomain S] [Algebra (Polynomial K) S]
  [Algebra K S] [IsScalarTower K (Polynomial K) S] [Module.Finite (Polynomial K) S] (a : K)

private abbrev t := algebraMap (Polynomial K) S (Polynomial.X - Polynomial.C a)
private abbrev I := (Ideal.span ({Polynomial.X - Polynomial.C a} : Set (Polynomial K))).map
  (algebraMap (Polynomial K) S)
private abbrev Fiber := {p : PrimeSpectrum S // t K S a ∈ p.asIdeal}

theorem finiteDomainPolynomialAlgebra_actual_fiber_finite
    (h : Function.Injective (algebraMap (Polynomial K) S)) :
    Finite (Fiber K S a) := by
  letI := finiteDomainPolynomialAlgebra_fiber_finite K S a h
  have hI : I K S a = Ideal.span {t K S a} := by
    unfold I t
    rw [Ideal.map_span, Set.image_singleton]
  exact Finite.of_surjective (principalQuotientPrimeEquiv (t K S a) (I K S a) hI)
    (principalQuotientPrimeEquiv (t K S a) (I K S a) hI).surjective

/-- The weighted order sum is unchanged when indexed by the actual
primes of the original algebra lying over the rational point. -/
theorem finiteDomainPolynomialAlgebra_actual_fiber_order_sum
    (h : Function.Injective (algebraMap (Polynomial K) S)) [Fintype (Fiber K S a)] :
    (Module.finrank (Polynomial K) S : ℕ∞) =
      ∑ p : Fiber K S a, Ring.ord (Localization.AtPrime p.val.asIdeal)
          (algebraMap S (Localization.AtPrime p.val.asIdeal) (t K S a)) *
        (Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime p.val.asIdeal)) : ℕ∞) := by
  letI := finiteDomainPolynomialAlgebra_fiber_finite K S a h
  letI : Fintype (PrimeSpectrum (S ⧸ I K S a)) := Fintype.ofFinite _
  have hI : I K S a = Ideal.span {t K S a} := by
    unfold I t
    rw [Ideal.map_span, Set.image_singleton]
  let e : PrimeSpectrum (S ⧸ I K S a) ≃ Fiber K S a :=
    principalQuotientPrimeEquiv (t K S a) (I K S a) hI
  rw [finiteDomainPolynomialAlgebra_fiber_order_sum K S a h, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  have hp : (e p).val = PrimeSpectrum.comap (Ideal.Quotient.mk (I K S a)) p := rfl
  -- Equality of primes identifies both their localizations and residue fields.
  change Ring.ord (Localization.AtPrime (PrimeSpectrum.comap (Ideal.Quotient.mk (I K S a)) p).asIdeal)
      (algebraMap S _ (t K S a)) *
      (Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime
        (PrimeSpectrum.comap (Ideal.Quotient.mk (I K S a)) p).asIdeal)) : ℕ∞) = _
  rw [← hp]


/-- The same formula in the natural numbers, with the local orders
converted from extended-natural composition lengths. -/
theorem finiteDomainPolynomialAlgebra_actual_fiber_order_sum_nat
    (h : Function.Injective (algebraMap (Polynomial K) S)) [Fintype (Fiber K S a)] :
    Module.finrank (Polynomial K) S =
      ∑ p : Fiber K S a, (Ring.ord (Localization.AtPrime p.val.asIdeal)
          (algebraMap S (Localization.AtPrime p.val.asIdeal) (t K S a))).toNat *
        Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime p.val.asIdeal)) := by
  let v (p : Fiber K S a) : ℕ∞ :=
    Ring.ord (Localization.AtPrime p.val.asIdeal)
        (algebraMap S (Localization.AtPrime p.val.asIdeal) (t K S a)) *
      (Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime p.val.asIdeal)) : ℕ∞)
  have H : (Module.finrank (Polynomial K) S : ℕ∞) = ∑ p, v p :=
    finiteDomainPolynomialAlgebra_actual_fiber_order_sum K S a h
  have hfin (p : Fiber K S a) : v p ≠ ⊤ := by
    have hp : v p ≤ ∑ q, v q := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p)
    rw [← H] at hp
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hp
  have hsum : ((∑ p, (v p).toNat : ℕ) : ℕ∞) = ∑ p, v p := by
    push_cast
    apply Finset.sum_congr rfl
    intro p _
    exact ENat.natCast_toNat (hfin p)
  have hNat : Module.finrank (Polynomial K) S = ∑ p, (v p).toNat := by
    exact_mod_cast H.trans hsum.symm
  simpa only [v, ENat.toNat_mul, ENat.toNat_natCast] using hNat


/-- Every prime in a rational fiber has height one. Its quotient prime
is minimal in the Artinian fiber, and the principal ideal theorem
bounds its height in the original integral algebra. -/
theorem finiteDomainPolynomialAlgebra_actual_fiber_height_one
    (h : Function.Injective (algebraMap (Polynomial K) S))
    (p : PrimeSpectrum S) (hp : t K S a ∈ p.asIdeal) : p.asIdeal.height = 1 := by
  let J := Ideal.span {t K S a}
  have hI : I K S a = J := by
    unfold I J t
    rw [Ideal.map_span, Set.image_singleton]
  letI : Module.Free (Polynomial K) S :=
    Module.free_iff_isTorsionFree.mpr (Module.isTorsionFree_iff_algebraMap_injective.mpr h)
  have hRank := finiteFreePolynomialAlgebra_quotient_finrank_eq K S a
  have hPos : 0 < Module.finrank K (S ⧸ I K S a) :=
    hRank.symm ▸ Module.finrank_pos_iff.mpr (inferInstance : Nontrivial S)
  letI : FiniteDimensional K (S ⧸ I K S a) := FiniteDimensional.of_finrank_pos hPos
  letI : IsArtinianRing (S ⧸ I K S a) := IsArtinianRing.of_finite K _
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite (Polynomial K) S
  let e := principalQuotientPrimeEquiv (t K S a) (I K S a) hI
  obtain ⟨q, hq⟩ := e.surjective (⟨p, hp⟩ : Fiber K S a)
  have hq' : q.asIdeal.comap (Ideal.Quotient.mk (I K S a)) = p.asIdeal :=
    congrArg (fun z : Fiber K S a => z.val.asIdeal) hq
  have hpmin : p.asIdeal ∈ (I K S a).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨q.asIdeal, IsArtinianRing.mem_minimalPrimes (bot_le : ⊥ ≤ q.asIdeal), hq'⟩
  have hpmin' : p.asIdeal ∈ J.minimalPrimes := hI ▸ hpmin
  have hup := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J p.asIdeal hpmin'
  have ht : t K S a ≠ 0 := by
    intro hzero
    have hz : Polynomial.X - Polynomial.C a = 0 := h (hzero.trans (map_zero _).symm)
    have hc := congrArg (fun p : Polynomial K => p.coeff 1) hz
    simp at hc
  have hne : p.asIdeal ≠ ⊥ := fun hbot => ht (Ideal.mem_bot.mp (hbot ▸ hp))
  exact le_antisymm hup (Order.one_le_iff_ne_zero.mpr
    (fun hz => hne (Ideal.height_eq_zero_iff_eq_bot.mp hz)))

end

end Uniruledness.AbelianCover
