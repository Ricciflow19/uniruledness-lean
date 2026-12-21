import Uniruledness.AbelianCover.PolynomialCurveProjection

/-!
# Horizontal and vertical prime points in an affine cylinder over a curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]

/-- A nonzero prime of height at most one in a domain has height one. -/
theorem prime_height_one_of_nonzero_le_one {R : Type u} [CommRing R] [IsDomain R]
    (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) (h : p.height ≤ 1) : p.height = 1 := by
  have h0 : p.height ≠ 0 := fun he => hp (Ideal.height_eq_zero_iff_eq_bot.mp he)
  exact le_antisymm h (Order.one_le_iff_ne_zero.mpr h0)

/-- Any nonzero prime in a finite-type domain of transcendence
degree one over a field is a maximal ideal. -/
theorem finiteTypeDomain_nonzeroPrime_isMaximal_of_trdeg_one
    (B : Type u) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (hTr : Algebra.trdeg K B = 1) (p : Ideal B) [p.IsPrime] (hp : p ≠ ⊥) : p.IsMaximal := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hUpper (q : Ideal B) [q.IsPrime] : q.height ≤ 1 := by
    rw [idealHeight_eq_coheight (CommRingCat.of B) (⟨q,inferInstance⟩ : Spec (CommRingCat.of B))]
    exact finiteTypeDomain_point_coheight_le_trdeg K B 1 (by simpa using hTr) _
  have hHeight := prime_height_one_of_nonzero_le_one p hp (hUpper p)
  obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p (show p ≠ ⊤ from Ideal.IsPrime.ne_top ‹p.IsPrime›)
  letI : q.IsPrime := hq.isPrime
  have he : p = q := by
    by_contra hne
    have hlt : p < q := lt_of_le_of_ne hpq hne
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [hHeight] at h
    have hbad := h.trans (hUpper q)
    norm_num at hbad
  exact he.symm ▸ hq

variable [IsAlgClosed K]

/-- A domain over an algebraically closed field with transcendence
degree zero is that field via its ground algebra map. -/
def algClosed_trdeg_zero_equiv (B : Type u) [CommRing B] [IsDomain B] [Algebra K B]
    (hTr : Algebra.trdeg K B = 0) : B ≃ₐ[K] K := by
  letI : Algebra.IsAlgebraic K B := trdeg_eq_zero_iff.mp hTr
  letI : Algebra.IsIntegral K B := Algebra.IsAlgebraic.isIntegral
  exact (AlgEquiv.ofBijective (Algebra.ofId K B) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- The base quotient by a prime of transcendence degree zero over
an algebraically closed field gives a ground-field evaluation. -/
theorem primeQuotient_trdeg_zero_evaluation
    (B : Type u) [CommRing B] [Algebra K B] (p : Ideal B) [p.IsPrime]
    (hTr : Algebra.trdeg K (B ⧸ p) = 0) :
    ∃ φ : B →ₐ[K] K, RingHom.ker φ.toRingHom = p := by
  let E := algClosed_trdeg_zero_equiv K (B ⧸ p) hTr
  let φ := E.toAlgHom.comp (Ideal.Quotient.mkₐ K p)
  refine ⟨φ,?_⟩
  ext b
  change E (Ideal.Quotient.mk p b) = 0 ↔ b ∈ p
  rw [← map_zero E,E.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

variable (B : Type u) [CommRing B] [IsDomain B]

/-- Denominators in the generic polynomial fiber are exactly the
nonzero constants of the base domain. -/
def polynomialGenericFiberDenominators : Submonoid (Polynomial B) :=
  Submonoid.map Polynomial.C (nonZeroDivisors B)

/-- A polynomial prime survives the generic fiber localization
exactly when its contraction to the coefficient ring is zero. -/
theorem polynomialGenericFiber_disjoint_iff (q : Ideal (Polynomial B)) :
    Disjoint (polynomialGenericFiberDenominators B : Set (Polynomial B)) (q : Set (Polynomial B)) ↔
      q.comap Polynomial.C = ⊥ := by
  constructor
  · intro h
    apply le_antisymm ?_ bot_le
    intro b hb
    rw [Ideal.mem_bot]
    by_contra hne
    have hB : b ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_ne_zero.mpr hne
    exact (Set.disjoint_left.mp h) ⟨b,hB,rfl⟩ hb
  · intro h
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,hb,rfl⟩ hq
    change b ∈ q.comap Polynomial.C at hq
    rw [h,Ideal.mem_bot] at hq
    exact nonZeroDivisors.ne_zero hb hq

/-- A nonzero prime of the polynomial algebra disjoint from the
generic-fiber denominators has height one. -/
theorem polynomialGenericFiber_prime_height_one
    (q : Ideal (Polynomial B)) [q.IsPrime] (hq : q ≠ ⊥)
    (hd : q.comap Polynomial.C = ⊥) : q.height = 1 := by
  let F := FractionRing B
  let T := Polynomial F
  let N := polynomialGenericFiberDenominators B
  letI : Algebra (Polynomial B) T := (Polynomial.mapRingHom (algebraMap B F)).toAlgebra
  letI : IsLocalization N T := Polynomial.isLocalization (nonZeroDivisors B) F
  have hDisj := (polynomialGenericFiber_disjoint_iff B q).mpr hd
  let Q := q.map (algebraMap (Polynomial B) T)
  letI : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N T q inferInstance hDisj
  have hEq := IsLocalization.height_map_of_disjoint (S := T) N q hDisj
  have hUpper : Q.height ≤ 1 := by
    rw [idealHeight_eq_coheight (CommRingCat.of T) (⟨Q,inferInstance⟩ : Spec (CommRingCat.of T))]
    exact finiteTypeDomain_point_coheight_le_trdeg F T 1 (by change Algebra.trdeg F (Polynomial F) = 1; exact Polynomial.trdeg_of_isDomain) _
  change Q.height = q.height at hEq
  exact prime_height_one_of_nonzero_le_one q hq (hEq ▸ hUpper)

end

end Uniruledness.AbelianCover
