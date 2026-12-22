import Uniruledness.AbelianCover.ScalarEulerLengthSymmetry

/-!
# Local intersection symmetry for principal divisors on integral surfaces
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators TensorProduct

noncomputable section

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- The localized length of a principal quotient is its usual local
principal order. -/
theorem localizedModuleLength_principalQuotient (p : PrimeSpectrum R) (b : R) :
    localizedModuleLength p (R ⧸ Ideal.span {b}) =
      Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R (Localization.AtPrime p.asIdeal) b) := by
  rw [localizedModuleLength,(localizedQuotientEquiv p (Ideal.span {b})).length_eq,
    Ideal.map_span,Set.image_singleton]
  rfl

/-- The local intersection multiplicity of the two principal
divisors, summed over height-one primes of the first divisor. -/
def localPrincipalIntersection (b a : R) (hb : b ≠ 0) : ℤ :=
  ∑ p ∈ heightOnePrimesContaining b hb,
    ((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R (Localization.AtPrime p.asIdeal) b)).toNat : ℤ) *
      ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ)

/-- The local principal intersection multiplicity equals the
scalar Euler characteristic of the first principal quotient. -/
theorem localPrincipalIntersection_eq_scalarEulerLength
    (b a : R) (hb : b ≠ 0)
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hLen : Module.length R (R ⧸ Ideal.span ({b,a} : Set R)) ≠ ⊤)
    (hAvoid : ∀ p ∈ heightOnePrimesContaining b hb, a ∉ p.asIdeal) :
    localPrincipalIntersection b a hb = scalarEulerLength (M := R ⧸ Ideal.span {b}) a := by
  have hKill : ∀ x : R ⧸ Ideal.span {b}, b • x = 0 := by
    have h : Ideal.Quotient.mk (Ideal.span {b}) b = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    intro x
    change (Ideal.Quotient.mk (Ideal.span {b}) b) * x = 0
    rw [h,zero_mul]
  have h := scalarEulerLength_associativity b a hb hDim hLen hAvoid _ hKill
  rw [h,localPrincipalIntersection]
  apply Finset.sum_congr rfl
  intro p _
  rw [scalarEulerPrimeContribution,localizedModuleLength_principalQuotient]

/-- The genuine local intersection of two principal divisors with
no common height-one component is symmetric. -/
theorem localPrincipalIntersection_comm
    (b a : R) (hb : b ≠ 0) (ha : a ≠ 0)
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hLen : Module.length R (R ⧸ Ideal.span ({b,a} : Set R)) ≠ ⊤)
    (hAvoid : ∀ p ∈ heightOnePrimesContaining b hb, a ∉ p.asIdeal) :
    localPrincipalIntersection b a hb = localPrincipalIntersection a b ha := by
  have hLen' : Module.length R (R ⧸ Ideal.span ({a,b} : Set R)) ≠ ⊤ := by
    rw [Set.pair_comm]
    exact hLen
  have hAvoid' (p : PrimeSpectrum R) (hp : p ∈ heightOnePrimesContaining a ha) :
      b ∉ p.asIdeal := by
    intro h
    obtain ⟨hp1,hpa⟩ := (mem_heightOnePrimesContaining a ha p).mp hp
    exact hAvoid p ((mem_heightOnePrimesContaining b hb p).mpr ⟨hp1,h⟩) hpa
  rw [localPrincipalIntersection_eq_scalarEulerLength b a hb hDim hLen hAvoid,
    localPrincipalIntersection_eq_scalarEulerLength a b ha hDim hLen' hAvoid']
  exact scalarEulerLength_comm_principalQuotients a b ha hb

end

end Uniruledness.AbelianCover
