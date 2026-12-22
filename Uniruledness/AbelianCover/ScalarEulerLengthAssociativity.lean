import Uniruledness.AbelianCover.ScalarEulerLengthPrimeQuotient
import Uniruledness.AbelianCover.LocalizedModuleLength
import Uniruledness.AbelianCover.HeightOnePrimeSupport

/-!
# Associativity of scalar Euler length in dimension two
-/

namespace Uniruledness.AbelianCover

open Order
open scoped BigOperators TensorProduct

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

open Classical in
/-- At a height-one prime, a nonzero prime quotient contributes one
if it is that prime and zero at all other height-one primes. -/
theorem localizedModuleLength_nonzeroPrimeQuotient
    (p q : PrimeSpectrum R) (hp : p.asIdeal.height = 1) (hq : q.asIdeal ≠ ⊥) :
    localizedModuleLength p (R ⧸ q.asIdeal) = if p = q then 1 else 0 := by
  classical
  by_cases h : p = q
  · subst q
    rw [if_pos rfl]
    exact localizedModuleLength_primeQuotient_same p
  · rw [if_neg h]
    apply localizedModuleLength_primeQuotient_of_not_le
    intro he
    have hne : q.asIdeal ≠ p.asIdeal := fun hEq => h (PrimeSpectrum.ext hEq.symm)
    letI : p.asIdeal.IsPrime := p.isPrime
    letI : q.asIdeal.IsPrime := q.isPrime
    have hHeight := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne he hne)
    have hOne : 1 ≤ q.asIdeal.height := Order.one_le_iff_ne_zero.mpr
      (fun h0 => hq (Ideal.height_eq_zero_iff_eq_bot.mp h0))
    rw [hp] at hHeight
    have hBad : (1 + 1 : ℕ∞) ≤ 1 := (add_le_add_right hOne 1).trans (by simpa only [add_comm] using hHeight)
    norm_num at hBad

/-- The local contribution to the scalar Euler length at a
height-one prime with its module multiplicity. -/
def scalarEulerPrimeContribution (a : R) (p : PrimeSpectrum R) (M : Type u)
    [AddCommGroup M] [Module R M] : ℤ :=
  (localizedModuleLength p M).toNat * ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ)

variable (b a : R) (hb : b ≠ 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The associativity formula on each cyclic prime quotient in a
domain of dimension at most two. -/
theorem scalarEulerLength_associativity_primeQuotient
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hAvoid : ∀ p ∈ heightOnePrimesContaining b hb, a ∉ p.asIdeal)
    (q : PrimeSpectrum R) (hKill : ∀ x : R ⧸ q.asIdeal, b • x = 0) :
    scalarEulerLength (M := R ⧸ q.asIdeal) a =
      ∑ p ∈ heightOnePrimesContaining b hb, scalarEulerPrimeContribution a p (R ⧸ q.asIdeal) := by
  classical
  letI : q.asIdeal.IsPrime := q.isPrime
  have hqMem : b ∈ q.asIdeal := by
    have hAnn : b ∈ Module.annihilator R (R ⧸ q.asIdeal) := Module.mem_annihilator.mpr hKill
    rw [Ideal.annihilator_quotient] at hAnn
    exact hAnn
  have hq0 : q.asIdeal ≠ ⊥ := fun h => hb (Ideal.mem_bot.mp (h ▸ hqMem))
  by_cases hq1 : q.asIdeal.height = 1
  · have hq : q ∈ heightOnePrimesContaining b hb :=
      (mem_heightOnePrimesContaining b hb q).mpr ⟨hq1,hqMem⟩
    rw [scalarEulerLength_primeQuotient q.asIdeal a (hAvoid q hq)]
    rw [Finset.sum_eq_single q]
    · rw [scalarEulerPrimeContribution,localizedModuleLength_primeQuotient_same]
      simp
    · intro p hp hne
      have hp1 := (mem_heightOnePrimesContaining b hb p).mp hp
      rw [scalarEulerPrimeContribution,
        localizedModuleLength_nonzeroPrimeQuotient p q hp1.1 hq0,if_neg hne]
      simp
    · exact fun hn => (hn hq).elim
  · have hMax : q.asIdeal.IsMaximal :=
      (prime_height_one_or_isMaximal_of_dim_le_two hDim q.asIdeal hq0).resolve_left hq1
    letI : q.asIdeal.IsMaximal := hMax
    rw [scalarEulerLength_eq_zero_of_finiteLength a (by
      rw [maximalIdeal_quotient_length_one]
      exact ENat.one_ne_top)]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hp1 := (mem_heightOnePrimesContaining b hb p).mp hp
    have hne : p ≠ q := fun he => hq1 (he ▸ hp1.1)
    rw [scalarEulerPrimeContribution,localizedModuleLength_nonzeroPrimeQuotient p q hp1.1 hq0,if_neg hne]
    simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
/-- The scalar Euler length on any finite module annihilated by a
nonzero scalar is the sum of the height-one localization multiplicities
times the scalar orders on the corresponding prime quotients. -/
theorem scalarEulerLength_associativity
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hLen : Module.length R (R ⧸ Ideal.span ({b,a} : Set R)) ≠ ⊤)
    (hAvoid : ∀ p ∈ heightOnePrimesContaining b hb, a ∉ p.asIdeal)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hKill : ∀ x : M, b • x = 0) :
    scalarEulerLength (M := M) a =
      ∑ p ∈ heightOnePrimesContaining b hb, scalarEulerPrimeContribution a p M := by
  classical
  let s := heightOnePrimesContaining b hb
  let motive (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] : Prop :=
    (∀ x : N, b • x = 0) → scalarEulerLength (M := N) a = ∑ p ∈ s, scalarEulerPrimeContribution a p N
  have hAll : motive M := by
    apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R inferInstance (motive := motive)
    · intro N _ _ _ _ _
      change scalarEulerLength (M := N) a = _
      rw [scalarEulerLength_eq_zero_of_finiteLength a (by rw [Module.length_eq_zero]; exact ENat.zero_ne_top)]
      symm
      apply Finset.sum_eq_zero
      intro p _
      unfold scalarEulerPrimeContribution localizedModuleLength
      letI : Subsingleton (Localization.AtPrime p.asIdeal ⊗[R] N) := inferInstance
      rw [Module.length_eq_zero]
      simp
    · intro N _ _ _ q e hN
      change scalarEulerLength (M := N) a = _
      have hQ (x : R ⧸ q.asIdeal) : b • x = 0 := by
        obtain ⟨y,rfl⟩ := e.surjective x
        rw [← e.map_smul,hN,map_zero]
      rw [scalarEulerLength_linearEquiv a e,
        scalarEulerLength_associativity_primeQuotient b a hb hDim hAvoid q hQ]
      apply Finset.sum_congr rfl
      intro p _
      rw [scalarEulerPrimeContribution,scalarEulerPrimeContribution,localizedModuleLength_linearEquiv p e]
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg he ih₁ ih₃ h₂
      change scalarEulerLength (M := N₂) a = _
      have h₁ (x : N₁) : b • x = 0 := hf (by rw [map_smul,h₂,map_zero])
      have h₃ (x : N₃) : b • x = 0 := by
        obtain ⟨y,rfl⟩ := hg x
        rw [← g.map_smul,h₂,map_zero]
      have hF₁ := scalarLengthsFinite_of_annihilated b a h₁ hLen
      have hF₂ := scalarLengthsFinite_of_annihilated b a h₂ hLen
      have hF₃ := scalarLengthsFinite_of_annihilated b a h₃ hLen
      rw [scalarEulerLength_add_of_exact a f g hf hg he hF₂ hF₁ hF₃,ih₁ h₁,ih₃ h₃,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hp1 := ((mem_heightOnePrimesContaining b hb p).mp hp).1
      have hf₁ := localizedModuleLength_ne_top_of_annihilated p hp1 b hb h₁
      have hf₃ := localizedModuleLength_ne_top_of_annihilated p hp1 b hb h₃
      simp only [scalarEulerPrimeContribution,localizedModuleLength_eq_add_of_exact p f g hf hg he,
        ENat.toNat_add hf₁ hf₃,Nat.cast_add,add_mul]
  exact hAll hKill

end

end Uniruledness.AbelianCover
