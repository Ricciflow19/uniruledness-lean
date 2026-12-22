import Uniruledness.AbelianCover.PolynomialCylinderHeight

/-!
# The fiber or horizontal-curve alternatives for a polynomial cylinder
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, the prime quotient at a
maximal ideal of a finitely generated algebra has transcendence degree zero. -/
theorem finiteType_maximalPrimeQuotient_trdeg_zero
    (B : Type u) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (p : Ideal B) [p.IsMaximal] : Algebra.trdeg K (B ⧸ p) = 0 := by
  let C := B ⧸ p
  letI : Field C := Ideal.Quotient.field p
  letI : Algebra.FiniteType K C := Algebra.FiniteType.quotient K p
  have hft : (algebraMap K C).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hf : (algebraMap K C).Finite := RingHom.finite_of_algHom_finiteType_of_isJacobsonRing
    (algebraMap K C) (RingHom.id C) (by simpa using hft)
  letI : FiniteDimensional K C := RingHom.finite_algebraMap.mp hf
  exact trdeg_eq_zero

/-- Adjoining one polynomial variable adds exactly one to the
transcendence degree over the given field. -/
theorem trdeg_polynomial_overField (B : Type u) [CommRing B] [IsDomain B] [Algebra K B] :
    Algebra.trdeg K (Polynomial B) = Algebra.trdeg K B + 1 := by
  rw [← Polynomial.trdeg_of_isDomain (R := B)]
  exact (trdeg_add_eq K B (A := Polynomial B)).symm

variable (B : Type u) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]

/-- A height-one nonhorizontal prime of the cylinder over an affine
integral curve is exactly a ground-field fiber. -/
theorem polynomialCylinder_verticalPrime_exists_evaluation
    (hTr : Algebra.trdeg K B = 1) (q : Ideal (Polynomial B)) [q.IsPrime]
    (hq : q.height = 1) (hVertical : q.comap Polynomial.C ≠ ⊥) :
    ∃ φ : B →ₐ[K] K, q = RingHom.ker (Polynomial.mapAlgHom φ).toRingHom := by
  let m := q.comap Polynomial.C
  letI : m.IsPrime := Ideal.IsPrime.comap Polynomial.C
  letI : m.IsMaximal := finiteTypeDomain_nonzeroPrime_isMaximal_of_trdeg_one K B hTr m hVertical
  let p : Spec (CommRingCat.of B) := ⟨m,inferInstance⟩
  obtain ⟨φ,hφ⟩ := affineFiniteType_closedPoint_evaluation K B p
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr inferInstance)
  let r := Polynomial.mapAlgHom φ
  let P := RingHom.ker r.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime _
  have hP : P = m.map Polynomial.C := by
    change RingHom.ker (Polynomial.mapRingHom φ.toRingHom) = m.map Polynomial.C
    rw [Polynomial.ker_mapRingHom,hφ]
  have hNonzero : P ≠ ⊥ := by
    intro he
    apply hVertical
    apply le_antisymm ?_ bot_le
    intro b hb
    have hb' : Polynomial.C b ∈ P := hP.symm ▸ Ideal.mem_map_of_mem Polynomial.C hb
    rw [he,Ideal.mem_bot,Polynomial.C_eq_zero] at hb'
    exact Ideal.mem_bot.mpr hb'
  have hpq : P ≤ q := by
    rw [hP,Ideal.map_le_iff_le_comap]
  have he : P = q := by
    by_contra hne
    have hlt := lt_of_le_of_ne hpq hne
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hPone := prime_height_one_of_nonzero_le_one P hNonzero
      ((Ideal.height_mono hpq).trans hq.le)
    rw [hPone,hq] at h
    norm_num at h
  exact ⟨φ,he.symm⟩

omit [Algebra.FiniteType K B] in
/-- A polynomial curve over a base quotient of transcendence degree
zero is the whole polynomial fiber, provided that its own quotient
has transcendence degree one. -/
theorem polynomialCurve_prime_eq_bot_of_base_trdeg_zero
    (hTr : Algebra.trdeg K B = 0) (q : Ideal (Polynomial B)) [q.IsPrime]
    (hCurve : Algebra.trdeg K (Polynomial B ⧸ q) = 1) : q = ⊥ := by
  let E := algClosed_trdeg_zero_equiv K B hTr
  letI : Algebra.FiniteType K B := Algebra.FiniteType.of_surjective E.symm.toAlgHom E.symm.surjective
  have hDim : Algebra.trdeg K (Polynomial B) = 1 := by
    rw [trdeg_polynomial_overField K B,hTr,zero_add]
  by_contra hne
  letI : q.IsMaximal := finiteTypeDomain_nonzeroPrime_isMaximal_of_trdeg_one K
    (Polynomial B) hDim q hne
  have h := finiteType_maximalPrimeQuotient_trdeg_zero K (Polynomial B) q
  rw [hCurve] at h
  norm_num at h

/-- A polynomial curve dominating a one-dimensional base has a nonzero
prime in the cylinder, and hence height one. -/
theorem polynomialCurve_prime_height_one_of_base_trdeg_one
    (hTr : Algebra.trdeg K B = 1) (q : Ideal (Polynomial B)) [q.IsPrime]
    (hCurve : Algebra.trdeg K (Polynomial B ⧸ q) = 1)
    (hHorizontal : q.comap Polynomial.C = ⊥) : q.height = 1 := by
  have hne : q ≠ ⊥ := by
    intro he
    let f := Ideal.Quotient.mkₐ K q
    have hf : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr (by
      rw [show RingHom.ker f = q from Ideal.mk_ker,he])
    have h := trdeg_le_of_injective f hf
    rw [trdeg_polynomial_overField K B,hTr,hCurve] at h
    norm_num at h
  exact polynomialGenericFiber_prime_height_one B q hne hHorizontal

end

end Uniruledness.AbelianCover
