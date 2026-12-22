import Uniruledness.AbelianCover.FractionAvoidingPrimes

/-!
# Local intersection reciprocity for a rational function
-/

namespace Uniruledness.AbelianCover

open Classical
open scoped BigOperators

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- The ordinary order of a regular element at a height-one localization,
read as an integer. -/
def heightOneLocalElementOrder (p : PrimeSpectrum R) (a : R) : ℤ :=
  (Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R (Localization.AtPrime p.asIdeal) a)).toNat

/-- The ordinary principal order of the image of an element in
the prime quotient. -/
def primeQuotientElementOrder (p : PrimeSpectrum R) (a : R) : ℤ :=
  (Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat

/-- Away from its zero locus, a regular element has zero order at
the actual prime localization. -/
theorem heightOneLocalElementOrder_eq_zero_of_notMem (p : PrimeSpectrum R) (a : R)
    (ha : a ∉ p.asIdeal) : heightOneLocalElementOrder p a = 0 := by
  rw [heightOneLocalElementOrder,Ring.ord_of_isUnit
    ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal a).mpr ha)]
  rfl

/-- The local intersection of a principal divisor with a rational
function has the same value when the two factors are exchanged.
The numerator and denominator are required to avoid the components
of the given principal divisor. -/
theorem localRationalIntersection_comm_of_proper
    (s f g : R) (hs : s ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hAvoid : ∀ p ∈ heightOnePrimesContaining s hs, f ∉ p.asIdeal ∧ g ∉ p.asIdeal) :
    ∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
      (heightOneLocalElementOrder p f - heightOneLocalElementOrder p g) *
        primeQuotientElementOrder p s =
    ∑ p ∈ heightOnePrimesContaining s hs,
      heightOneLocalElementOrder p s *
        (primeQuotientElementOrder p f - primeQuotientElementOrder p g) := by
  let A := heightOnePrimesContaining f hf
  let B := heightOnePrimesContaining g hg
  have hF : ∀ p ∈ A, s ∉ p.asIdeal := by
    intro p hp h
    obtain ⟨hp1,hpf⟩ := (mem_heightOnePrimesContaining f hf p).mp hp
    exact (hAvoid p ((mem_heightOnePrimesContaining s hs p).mpr ⟨hp1,h⟩)).1 hpf
  have hG : ∀ p ∈ B, s ∉ p.asIdeal := by
    intro p hp h
    obtain ⟨hp1,hpg⟩ := (mem_heightOnePrimesContaining g hg p).mp hp
    exact (hAvoid p ((mem_heightOnePrimesContaining s hs p).mpr ⟨hp1,h⟩)).2 hpg
  have hSumF : (∑ p ∈ A ∪ B, heightOneLocalElementOrder p f * primeQuotientElementOrder p s) =
      localPrincipalIntersection f s hf := by
    change _ = ∑ p ∈ A, heightOneLocalElementOrder p f * primeQuotientElementOrder p s
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro p hp hn
    have hpB := (Finset.mem_union.mp hp).resolve_left hn
    have hp1 := ((mem_heightOnePrimesContaining g hg p).mp hpB).1
    have hpf : f ∉ p.asIdeal := fun h => hn ((mem_heightOnePrimesContaining f hf p).mpr ⟨hp1,h⟩)
    rw [heightOneLocalElementOrder_eq_zero_of_notMem p f hpf,zero_mul]
  have hSumG : (∑ p ∈ A ∪ B, heightOneLocalElementOrder p g * primeQuotientElementOrder p s) =
      localPrincipalIntersection g s hg := by
    change _ = ∑ p ∈ B, heightOneLocalElementOrder p g * primeQuotientElementOrder p s
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro p hp hn
    have hpA := (Finset.mem_union.mp hp).resolve_right hn
    have hp1 := ((mem_heightOnePrimesContaining f hf p).mp hpA).1
    have hpg : g ∉ p.asIdeal := fun h => hn ((mem_heightOnePrimesContaining g hg p).mpr ⟨hp1,h⟩)
    rw [heightOneLocalElementOrder_eq_zero_of_notMem p g hpg,zero_mul]
  simp_rw [sub_mul,mul_sub]
  rw [Finset.sum_sub_distrib,hSumF,hSumG,
    localPrincipalIntersection_comm_of_proper f s hf hs hDim hF,
    localPrincipalIntersection_comm_of_proper g s hg hs hDim hG,
    Finset.sum_sub_distrib]
  rfl

end

end Uniruledness.AbelianCover
