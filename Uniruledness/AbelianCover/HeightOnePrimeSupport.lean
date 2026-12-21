import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Height

/-!
# Height-one primes of a nonzero principal divisor in a Noetherian domain
-/

namespace Uniruledness.AbelianCover

open Order

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- The height-one primes containing a nonzero element of a
Noetherian domain form a finite set. -/
theorem heightOnePrimes_containing_finite (b : R) (hb : b ≠ 0) :
    {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ b ∈ p.asIdeal}.Finite := by
  apply Set.Finite.of_injOn (f := fun p : PrimeSpectrum R => p.asIdeal)
    (t := (Ideal.span {b}).minimalPrimes)
  · intro p hp
    letI : p.asIdeal.IsPrime := p.isPrime
    letI : p.asIdeal.FiniteHeight := inferInstance
    have h : ¬IsUnit b := fun hUnit => p.isPrime.ne_top
      (p.asIdeal.eq_top_of_isUnit_mem hp.2 hUnit)
    have he : (Ideal.span {b}).height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hb) h
    apply Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem p.asIdeal).mpr hp.2)
    rw [hp.1,he]
  · intro p _ q _ he
    exact PrimeSpectrum.ext he
  · exact Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {b})

/-- The canonical finite support set for the height-one primes
containing a nonzero element. -/
def heightOnePrimesContaining (b : R) (hb : b ≠ 0) : Finset (PrimeSpectrum R) :=
  (heightOnePrimes_containing_finite b hb).toFinset

theorem mem_heightOnePrimesContaining (b : R) (hb : b ≠ 0) (p : PrimeSpectrum R) :
    p ∈ heightOnePrimesContaining b hb ↔ p.asIdeal.height = 1 ∧ b ∈ p.asIdeal :=
  Set.Finite.mem_toFinset _

/-- A nonzero prime of a domain of Krull dimension at most two
is either of height one or a maximal ideal. -/
theorem prime_height_one_or_isMaximal_of_dim_le_two
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) : p.height = 1 ∨ p.IsMaximal := by
  by_cases h : p.IsMaximal
  · exact Or.inr h
  · obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p (show p ≠ ⊤ from Ideal.IsPrime.ne_top ‹p.IsPrime›)
    letI : q.IsPrime := hq.isPrime
    have hlt : p < q := lt_of_le_of_ne hpq (fun he => h (he.symm ▸ hq))
    have hUpper : q.height ≤ 2 :=
      WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans hDim)
    have hAdd := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hUpper
    have hAdd' : p.height + 1 ≤ 1 + 1 := hAdd.trans (by norm_num)
    have hOne : p.height ≤ 1 :=
      (ENat.add_le_add_iff_right (by simp)).mp hAdd'
    exact Or.inl (le_antisymm hOne (Order.one_le_iff_ne_zero.mpr
      (fun he => hp (Ideal.height_eq_zero_iff_eq_bot.mp he))))

end

end Uniruledness.AbelianCover
