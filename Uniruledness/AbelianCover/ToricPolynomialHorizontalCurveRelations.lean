import Uniruledness.AbelianCover.ToricPolynomialVerticalLineRelations

/-!
# Principal relations for affine curves dominating their projected base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Base := MvPolynomial (Fin 2) K
private abbrev Ambient := Polynomial (Base K)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the projected base is zero-dimensional, the actual curve
point in the polynomial chart is a vertical affine line. -/
theorem toricPolynomialCurve_isVertical_of_base_trdeg_zero
    (p : Spec (CommRingCat.of (Ambient K)))
    (hCurve : Algebra.trdeg K (Ambient K ⧸ p.asIdeal) = 1)
    (hBase : Algebra.trdeg K (Base K ⧸ polynomialProjectionIdeal (Base K) p.asIdeal) = 0) :
    ∃ φ : Base K →ₐ[K] K, p = polynomialVerticalLinePrime K φ := by
  let P := polynomialProjectionIdeal (Base K) p.asIdeal
  let B := Base K ⧸ P
  let r := polynomialCylinderMap K (Base K) p.asIdeal
  let Q := polynomialCylinderPrime K (Base K) p.asIdeal
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : P.IsPrime := polynomialProjectionIdeal_isPrime (Base K) p.asIdeal
  letI : Q.IsPrime := polynomialCylinderPrime_isPrime K (Base K) p.asIdeal
  have hTr : Algebra.trdeg K (Polynomial B ⧸ Q) = 1 :=
    (polynomialCylinderPrimeQuotientEquiv K (Base K) p.asIdeal).trdeg_eq.symm.trans hCurve
  have hQ : Q = ⊥ := polynomialCurve_prime_eq_bot_of_base_trdeg_zero K B hBase Q hTr
  let E := algClosed_trdeg_zero_equiv K B hBase
  let φ := E.toAlgHom.comp (Ideal.Quotient.mkₐ K P)
  have hKer : RingHom.ker r.toRingHom = p.asIdeal := by
    have h := polynomialCylinderPrime_comap K (Base K) p.asIdeal
    change Q.comap r.toRingHom = p.asIdeal at h
    rw [hQ,← RingHom.ker_eq_comap_bot] at h
    exact h
  have hinj : Function.Injective (Polynomial.mapAlgHom E.toAlgHom) :=
    Polynomial.map_injective E.toRingHom E.injective
  refine ⟨φ,PrimeSpectrum.ext ?_⟩
  change p.asIdeal = RingHom.ker (Polynomial.mapAlgHom φ).toRingHom
  rw [← hKer]
  ext f
  change r f = 0 ↔ (Polynomial.mapAlgHom φ) f = 0
  rw [← Polynomial.mapAlgHom_comp K]
  change r f = 0 ↔ (Polynomial.mapAlgHom E.toAlgHom) (r f) = 0
  exact ⟨fun h => h ▸ map_zero _,fun h => hinj (h.trans (map_zero _).symm)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An affine curve with one-dimensional projected base is the sole
horizontal term of a principal cycle on the actual integral closed
completion of its projection cylinder. Every other nonzero term
in the ambient affine chart is a vertical affine line. -/
theorem exists_toricHorizontalCurve_principalRelation
    (j : MaximalChart) (p : Spec (CommRingCat.of (Ambient K)))
    (hCurve : Algebra.trdeg K (Ambient K ⧸ p.asIdeal) = 1)
    (hBase : Algebra.trdeg K (Base K ⧸ polynomialProjectionIdeal (Base K) p.asIdeal) = 1) :
    ∃ (S : ToricIntegralClosedSurface K) (v : letI := S.integral; S.toScheme.functionField),
      toricSurfacePrincipalCycle K S v (toricPolynomialCylinderChart K j p) = 1 ∧
      ∀ p' : Spec (CommRingCat.of (Ambient K)),
        toricSurfacePrincipalCycle K S v (toricPolynomialCylinderChart K j p') ≠ 0 →
          p' = p ∨ ∃ φ : Base K →ₐ[K] K, p' = polynomialVerticalLinePrime K φ := by
  classical
  let g := toricPolynomialCylinderChart K j
  let P := polynomialProjectionIdeal (Base K) p.asIdeal
  let B := Base K ⧸ P
  let r := polynomialCylinderMap K (Base K) p.asIdeal
  let i := Spec.map (CommRingCat.ofHom r.toRingHom)
  let Q := polynomialCylinderPrime K (Base K) p.asIdeal
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : P.IsPrime := polynomialProjectionIdeal_isPrime (Base K) p.asIdeal
  letI : Q.IsPrime := polynomialCylinderPrime_isPrime K (Base K) p.asIdeal
  letI : Algebra.FiniteType K B := Algebra.FiniteType.quotient K P
  have hTr : Algebra.trdeg K (Polynomial B ⧸ Q) = 1 :=
    (polynomialCylinderPrimeQuotientEquiv K (Base K) p.asIdeal).trdeg_eq.symm.trans hCurve
  have hCo : Q.comap Polynomial.C = ⊥ := polynomialCylinderPrime_comap_C K (Base K) p.asIdeal
  have hQ : Q.height = 1 := polynomialCurve_prime_height_one_of_base_trdeg_one K B hBase Q hTr hCo
  let q : Spec (CommRingCat.of (Polynomial B)) := ⟨Q,inferInstance⟩
  have hqp : i q = p := PrimeSpectrum.ext (polynomialCylinderPrime_comap K (Base K) p.asIdeal)
  have hDim : Algebra.trdeg K (Polynomial B) = (2 : Cardinal.{u}) := by
    rw [trdeg_polynomial_overField K B,hBase]
    norm_num
  have hr := polynomialCylinderMap_surjective K (Base K) p.asIdeal
  obtain ⟨S,l,hl,hComp,hRange⟩ := exists_toricSurfaceOpenChartCompletion_overGround K g
    (toricPolynomialCylinderChart_ground K j) r hr hDim
  letI := S.integral
  letI := S.noetherian
  letI : IsOpenImmersion l := hl
  letI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hr
  let F := FractionRing B
  let T := Polynomial F
  let N := polynomialGenericFiberDenominators B
  letI : Algebra (Polynomial B) T := (Polynomial.mapRingHom (algebraMap B F)).toAlgebra
  letI : IsLocalization N T := Polynomial.isLocalization (nonZeroDivisors B) F
  letI : Nonempty (Spec (CommRingCat.of (Polynomial B))) := ⟨q⟩
  have hDisj := (polynomialGenericFiber_disjoint_iff B Q).mpr hCo
  obtain ⟨v,hv⟩ := exists_principalOrder_on_factorialLocalization l q
    ((idealHeight_eq_coheight _ q).symm.trans hQ) N T hDisj
  have hCoeff (q' : Spec (CommRingCat.of (Polynomial B))) :
      toricSurfacePrincipalCycle K S v (g (i q')) = Scheme.ord v (l q') :=
    toricSurfacePrincipalCycle_apply_chart K g i S l hComp v q'
  refine ⟨S,v,?_,?_⟩
  · rw [← hqp,hCoeff,hv q hDisj,if_pos rfl]
  · intro p' hp'
    change toricSurfacePrincipalCycle K S v (g p') ≠ 0 at hp'
    by_cases hpRange : p' ∈ Set.range i
    · obtain ⟨q',rfl⟩ := hpRange
      rw [hCoeff] at hp'
      have hHeight : coheight q' = 1 := by
        by_contra hne
        have hne' : coheight (l q') ≠ 1 := fun h =>
          hne ((coheight_eq_of_isOpenImmersion (x := q') l).symm.trans h)
        exact hp' (Scheme.ord_eq_zero_of_coheight_neq_one hne' v)
      by_cases hHorizontal : q'.asIdeal.comap Polynomial.C = ⊥
      · have hDisj' := (polynomialGenericFiber_disjoint_iff B q'.asIdeal).mpr hHorizontal
        rw [hv q' hDisj'] at hp'
        have he : q' = q := by
          by_contra hn
          rw [if_neg hn] at hp'
          exact hp' rfl
        exact Or.inl ((congrArg i he).trans hqp)
      · letI : q'.asIdeal.IsPrime := q'.isPrime
        obtain ⟨ψ,hψ⟩ := polynomialCylinder_verticalPrime_exists_evaluation K B hBase
          q'.asIdeal ((idealHeight_eq_coheight _ q').trans hHeight) hHorizontal
        let φ := ψ.comp (Ideal.Quotient.mkₐ K P)
        refine Or.inr ⟨φ,PrimeSpectrum.ext ?_⟩
        change q'.asIdeal.comap r.toRingHom = RingHom.ker (Polynomial.mapAlgHom φ).toRingHom
        rw [hψ]
        ext f
        change (Polynomial.mapAlgHom ψ) (r f) = 0 ↔ (Polynomial.mapAlgHom φ) f = 0
        exact Iff.of_eq (congrArg (· = 0)
          (DFunLike.congr_fun (Polynomial.mapAlgHom_comp K ψ (Ideal.Quotient.mkₐ K P)) f))
    · exact (hp' (toricSurfacePrincipalCycle_apply_chart_outside K g i S l
        hComp hRange v p' hpRange)).elim

end

end Uniruledness.AbelianCover
