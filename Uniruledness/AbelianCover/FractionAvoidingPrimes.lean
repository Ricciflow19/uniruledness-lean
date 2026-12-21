import Uniruledness.AbelianCover.ProperPrincipalIntersectionLength

/-!
# Representing a rational function with numerator and denominator
avoiding finitely many prime ideals
-/

namespace Uniruledness.AbelianCover

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Every element of the prime complement maps to a unit in the
fraction field of a domain. -/
theorem primeComplement_fractionMap_isUnit (p : PrimeSpectrum R)
    (x : p.asIdeal.primeCompl) : IsUnit (algebraMap R F x) :=
  isUnit_iff_ne_zero.mpr (fun h => (show (x : R) ∉ p.asIdeal from x.property)
    (((IsFractionRing.injective R F) (h.trans (map_zero _).symm)).symm ▸ p.asIdeal.zero_mem))

/-- The canonical embedding of a prime localization into the
fraction field. -/
def primeLocalizationToFractionField (p : PrimeSpectrum R) :
    Localization.AtPrime p.asIdeal →+* F :=
  IsLocalization.lift (primeComplement_fractionMap_isUnit F p)

theorem primeLocalizationToFractionField_algebraMap (p : PrimeSpectrum R) (x : R) :
    primeLocalizationToFractionField F p (algebraMap R (Localization.AtPrime p.asIdeal) x) =
      algebraMap R F x := IsLocalization.lift_eq _ _

theorem primeLocalizationToFractionField_injective (p : PrimeSpectrum R) :
    Function.Injective (primeLocalizationToFractionField F p) := by
  apply (IsLocalization.lift_injective_iff (primeComplement_fractionMap_isUnit F p)).mpr
  intro x y
  constructor
  · intro h
    apply congrArg (algebraMap R F)
    apply IsLocalization.injective (M := p.asIdeal.primeCompl) (Localization.AtPrime p.asIdeal) ?_ h
    intro r hr
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hr (he.symm ▸ p.asIdeal.zero_mem))
  · intro h
    exact congrArg (algebraMap R (Localization.AtPrime p.asIdeal)) (IsFractionRing.injective R F h)

/-- The ideal of denominators that clear a given fraction. -/
def fractionDenominatorIdeal (v : F) : Ideal R where
  carrier := {b | ∃ a : R, algebraMap R F a = algebraMap R F b * v}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro b c ⟨a,ha⟩ ⟨d,hd⟩
    exact ⟨a+d,by rw [map_add,map_add,ha,hd,add_mul]⟩
  smul_mem' := by
    rintro r b ⟨a,ha⟩
    refine ⟨r*a,?_⟩
    change algebraMap R F (r*a) = algebraMap R F (r*b) * v
    rw [map_mul,map_mul,ha,mul_assoc]

/-- If a rational function is a unit at a prime localization, its
denominator ideal is not contained in that prime. -/
theorem fractionDenominatorIdeal_not_le_of_unit (v : F) (p : PrimeSpectrum R)
    (u : (Localization.AtPrime p.asIdeal)ˣ)
    (hu : primeLocalizationToFractionField F p u = v) :
    ¬ fractionDenominatorIdeal F v ≤ p.asIdeal := by
  let A := Localization.AtPrime p.asIdeal
  let f := primeLocalizationToFractionField F p
  obtain ⟨⟨x,y⟩,he⟩ := IsLocalization.mk'_surjective (S := A) p.asIdeal.primeCompl (u : A)
  have hEq : (u : A) * algebraMap R A y = algebraMap R A x := by
    rw [← he]
    exact IsLocalization.mk'_spec A x y
  have h := congrArg f hEq
  change f ((u : A) * algebraMap R A y) = f (algebraMap R A x) at h
  rw [map_mul,primeLocalizationToFractionField_algebraMap,primeLocalizationToFractionField_algebraMap] at h
  change f (u : A) = v at hu
  rw [hu,mul_comm] at h
  intro hLe
  exact y.property (hLe (show (y : R) ∈ fractionDenominatorIdeal F v from ⟨x,h.symm⟩))

/-- If a rational function is a unit at every prime in a finite
set, one regular numerator and one regular nonzero denominator
represent it and both avoid all of those primes. -/
theorem fraction_eq_div_avoiding_primes (v : F) (hv : v ≠ 0)
    (s : Finset (PrimeSpectrum R))
    (hUnit : ∀ p ∈ s, ∃ u : (Localization.AtPrime p.asIdeal)ˣ,
      primeLocalizationToFractionField F p u = v) :
    ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap R F x / algebraMap R F y = v ∧
      ∀ p ∈ s, x ∉ p.asIdeal ∧ y ∉ p.asIdeal := by
  classical
  by_cases hs : s.Nonempty
  · let D : Ideal R := fractionDenominatorIdeal F v
    have hNot (p : PrimeSpectrum R) (hp : p ∈ s) : ¬D ≤ p.asIdeal := by
      obtain ⟨u,hu⟩ := hUnit p hp
      exact fractionDenominatorIdeal_not_le_of_unit F v p u hu
    obtain ⟨p₀,hp₀⟩ := hs
    have hSub : ¬ (D : Set R) ⊆ ⋃ p ∈ (s : Set (PrimeSpectrum R)), (p.asIdeal : Set R) := by
      intro h
      obtain ⟨p,hp,hLe⟩ := (Ideal.subset_union_prime p₀ p₀
        (fun p _ _ _ => p.isPrime)).mp h
      exact hNot p hp hLe
    obtain ⟨y,hy,hAvoid⟩ := Set.not_subset.mp hSub
    obtain ⟨x,hxy⟩ : ∃ x : R, algebraMap R F x = algebraMap R F y * v := hy
    have hY (p : PrimeSpectrum R) (hp : p ∈ s) : y ∉ p.asIdeal := fun h =>
      hAvoid (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,h⟩⟩)
    have hy0 : y ≠ 0 := fun h => hY p₀ hp₀ (h.symm ▸ p₀.asIdeal.zero_mem)
    have hMapY : algebraMap R F y ≠ 0 := fun h =>
      hy0 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
    have hx0 : x ≠ 0 := by
      intro h
      rw [h,map_zero] at hxy
      exact (mul_ne_zero hMapY hv) hxy.symm
    refine ⟨x,y,hx0,hy0,by rw [hxy,mul_comm,mul_div_cancel_right₀ v hMapY],?_⟩
    intro p hp
    obtain ⟨u,hu⟩ := hUnit p hp
    let A := Localization.AtPrime p.asIdeal
    let f := primeLocalizationToFractionField F p
    have hLocal : algebraMap R A x = algebraMap R A y * (u : A) := by
      apply primeLocalizationToFractionField_injective F p
      change f (algebraMap R A x) = f (algebraMap R A y * (u : A))
      rw [map_mul,primeLocalizationToFractionField_algebraMap,
        primeLocalizationToFractionField_algebraMap,hu]
      exact hxy
    have hYUnit : IsUnit (algebraMap R A y) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal y).mpr (hY p hp)
    have hXUnit : IsUnit (algebraMap R A x) := hLocal.symm ▸ hYUnit.mul u.isUnit
    exact ⟨(IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal x).mp hXUnit,hY p hp⟩
  · have hEmpty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective R v
    have hy0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    have hx0 : x ≠ 0 := by
      intro h
      rw [h,map_zero,zero_div] at hxy
      exact hv hxy.symm
    exact ⟨x,y,hx0,hy0,hxy,by simp [hEmpty]⟩

end

end Uniruledness.AbelianCover
