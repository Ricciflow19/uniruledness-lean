import Uniruledness.AbelianCover.ToricCurveOnSurfaceChart

/-!
# The dimension of a prime divisor in a finite-type factorial affine chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]

/-- A finite type domain has finite natural-number transcendence degree. -/
theorem finiteTypeDomain_exists_nat_trdeg (A : Type u) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ n : ℕ, Algebra.trdeg K A = (n : Cardinal.{u}) := by
  obtain ⟨m,j,hj,hFinite⟩ := exists_finite_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin m) K
  letI : Algebra B A := j.toRingHom.toAlgebra
  letI : Module.Finite B A := RingHom.finite_algebraMap.mp hFinite
  letI : Algebra.IsIntegral B A := inferInstance
  letI : Algebra.IsAlgebraic B A := inferInstance
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hj
  letI : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq' (by
    ext x
    exact (j.commutes x).symm)
  have hTr := trdeg_add_eq K B (A := A)
  rw [trdeg_eq_zero (R := B) (A := A),add_zero,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin] at hTr
  exact ⟨m,by simpa using hTr.symm⟩

/-- For a finite type domain, maximal-ideal heights give the Krull
dimension expressed by its transcendence degree. -/
theorem finiteTypeDomain_ringKrullDim_eq_nat (A : Type u) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    (h : Algebra.trdeg K A = (n : Cardinal.{u})) :
    ringKrullDim A = (n : WithBot ℕ∞) := by
  have hMax (p : Ideal A) [p.IsMaximal] : p.height = n := by
    let x : Spec (CommRingCat.of A) := ⟨p,inferInstance⟩
    have hx : IsClosed ({x} : Set (Spec (CommRingCat.of A))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr inferInstance
    exact (idealHeight_eq_coheight _ x).trans (finiteTypeDomain_closedPoint_coheight_eq_trdeg K A n h x hx)
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro p hp
    letI : p.IsMaximal := hp
    rw [hMax p]
    rfl
  · obtain ⟨p,hp⟩ := Ideal.exists_maximal A
    letI : p.IsMaximal := hp
    have hh := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
    rw [hMax p] at hh
    exact hh

/-- A height-one prime in a factorial affine threefold has quotient
transcendence degree two. -/
theorem finiteTypeFactorialDomain_heightOne_quotient_trdeg_two
    (A : Type u) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Algebra K A] [Algebra.FiniteType K A]
    (hA : Algebra.trdeg K A = (3 : Cardinal.{u}))
    (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    Algebra.trdeg K (A ⧸ p) = (2 : Cardinal.{u}) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨r,hr,hPrime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (I := p)
    inferInstance (Ideal.ne_bot_of_height_eq_one hp)
  have hSpan := Ideal.eq_span_singleton_of_height_eq_one hp hr hPrime
  letI : Algebra.FiniteType K (A ⧸ p) := Algebra.FiniteType.quotient K p
  obtain ⟨m,hm⟩ := finiteTypeDomain_exists_nat_trdeg K (A ⧸ p)
  have hDimA := finiteTypeDomain_ringKrullDim_eq_nat K A 3 hA
  have hDimP := finiteTypeDomain_ringKrullDim_eq_nat K (A ⧸ p) m hm
  obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p (show p ≠ ⊤ from Ideal.IsPrime.ne_top inferInstance)
  letI : q.IsMaximal := hq
  letI : q.IsPrime := inferInstance
  have hq3 : q.height = 3 := by
    let x : Spec (CommRingCat.of A) := ⟨q,inferInstance⟩
    have hx : IsClosed ({x} : Set (Spec (CommRingCat.of A))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr hq
    exact (idealHeight_eq_coheight _ x).trans (finiteTypeDomain_closedPoint_coheight_eq_trdeg K A 3 hA x hx)
  have hLo := Ideal.height_le_ringKrullDim_quotient_add_one (p := q) (hpq hr)
  have hUp := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_iff_ne_zero.mpr hPrime.ne_zero)
  rw [← hSpan,hq3,hDimP] at hLo
  rw [← hSpan,hDimP,hDimA] at hUp
  have hEq : (m : WithBot ℕ∞) + 1 = 3 := le_antisymm hUp hLo
  have hm' : m + 1 = 3 := by exact_mod_cast hEq
  have hm2 : m = 2 := by omega
  rwa [hm2] at hm

end

end Uniruledness.AbelianCover
