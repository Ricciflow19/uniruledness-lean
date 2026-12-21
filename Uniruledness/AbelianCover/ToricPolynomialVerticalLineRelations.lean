import Uniruledness.AbelianCover.ToricSurfaceChartPrincipalCycles
import Uniruledness.AbelianCover.PolynomialCylinderPrimeClassification

/-!
# Rational relations for projection fibers in a polynomial toric chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Base := MvPolynomial (Fin 2) K
private abbrev Ambient := Polynomial (Base K)
private abbrev Plane := Polynomial (Polynomial K)

/-- A plane in the polynomial chart, obtained by fixing the first
base coordinate and retaining the second base coordinate. -/
def polynomialBasePlaneMap (a : K) : Base K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun k => if k = 0 then Polynomial.C a else Polynomial.X)

/-- The two coordinates on the plane are independent of the fixed
base coordinate. -/
theorem polynomialBasePlaneMap_surjective (a : K) :
    Function.Surjective (polynomialBasePlaneMap K a) := by
  let r := polynomialBasePlaneMap K a
  let s : Polynomial K →ₐ[K] Base K := Polynomial.aeval (MvPolynomial.X (1 : Fin 2))
  have h : r.comp s = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    change r (s Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X]
    simp [r,polynomialBasePlaneMap]
  intro b
  exact ⟨s b,DFunLike.congr_fun h b⟩

/-- Evaluating both base coordinates factors through the plane
that fixes the first coordinate. -/
theorem polynomialBasePlaneMap_evaluation (φ : Base K →ₐ[K] K) :
    (Polynomial.aeval (φ (MvPolynomial.X (1 : Fin 2)))).comp
      (polynomialBasePlaneMap K (φ (MvPolynomial.X (0 : Fin 2)))) = φ := by
  apply MvPolynomial.algHom_ext
  intro k
  fin_cases k <;> simp [polynomialBasePlaneMap]

/-- The actual generic point of the vertical affine line determined by
a ground-field evaluation of the two base variables. -/
def polynomialVerticalLinePrime (φ : Base K →ₐ[K] K) : Spec (CommRingCat.of (Ambient K)) :=
  ⟨RingHom.ker (Polynomial.mapAlgHom φ).toRingHom,RingHom.ker_isPrime _⟩

/-- The height-one prime of the fiber inside its two-dimensional plane. -/
def polynomialPlaneFiberPrime (b : K) : Spec (CommRingCat.of (Plane K)) :=
  ⟨RingHom.ker (Polynomial.mapAlgHom (Polynomial.aeval b)).toRingHom,RingHom.ker_isPrime _⟩

theorem polynomialPlaneFiberPrime_height (b : K) :
    coheight (polynomialPlaneFiberPrime K b) = 1 := by
  let q := polynomialPlaneFiberPrime K b
  rw [← idealHeight_eq_coheight _ q]
  have hq : q.asIdeal = Ideal.span {Polynomial.C (Polynomial.X - Polynomial.C b)} := by
    change RingHom.ker (Polynomial.mapRingHom (Polynomial.evalRingHom b)) = _
    rw [Polynomial.ker_mapRingHom,Polynomial.ker_evalRingHom,Ideal.map_span,Set.image_singleton]
  have hz : Polynomial.C (Polynomial.X - Polynomial.C b) ≠ (0 : Plane K) := by
    exact fun h => Polynomial.X_sub_C_ne_zero b (Polynomial.C_eq_zero.mp h)
  letI : q.asIdeal.IsPrime := q.isPrime
  rw [hq]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
    (fun hu => q.isPrime.ne_top (hq.trans (Ideal.span_singleton_eq_top.mpr hu)))

theorem polynomialPlaneFiberPrime_image (φ : Base K →ₐ[K] K) :
    Spec.map (CommRingCat.ofHom (Polynomial.mapAlgHom
      (polynomialBasePlaneMap K (φ (MvPolynomial.X (0 : Fin 2))))).toRingHom)
      (polynomialPlaneFiberPrime K (φ (MvPolynomial.X (1 : Fin 2)))) =
      polynomialVerticalLinePrime K φ := by
  apply PrimeSpectrum.ext
  ext f
  change (Polynomial.mapAlgHom (Polynomial.aeval (φ (MvPolynomial.X (1 : Fin 2)))))
      ((Polynomial.mapAlgHom (polynomialBasePlaneMap K (φ (MvPolynomial.X (0 : Fin 2))))) f) = 0 ↔
    (Polynomial.mapAlgHom φ) f = 0
  have h := polynomialBasePlaneMap_evaluation K φ
  have he : (Polynomial.mapAlgHom (Polynomial.aeval (φ (MvPolynomial.X (1 : Fin 2))))).comp
      (Polynomial.mapAlgHom (polynomialBasePlaneMap K (φ (MvPolynomial.X (0 : Fin 2))))) =
      Polynomial.mapAlgHom φ := by
    rw [Polynomial.mapAlgHom_comp,h]
  exact (DFunLike.congr_fun he f) ▸ Iff.rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Every vertical affine line in a maximal toric chart is the sole
term on that chart of the pushforward of a principal divisor on a
genuine proper integral closed surface. -/
theorem exists_toricVerticalLine_principalRelation (j : MaximalChart) (φ : Base K →ₐ[K] K) :
    ∃ (S : ToricIntegralClosedSurface K) (v : letI := S.integral; S.toScheme.functionField),
      ∀ p : Spec (CommRingCat.of (Ambient K)),
        toricSurfacePrincipalCycle K S v (toricPolynomialCylinderChart K j p) =
          if p = polynomialVerticalLinePrime K φ then 1 else 0 := by
  let g := toricPolynomialCylinderChart K j
  let a := φ (MvPolynomial.X (0 : Fin 2))
  let b := φ (MvPolynomial.X (1 : Fin 2))
  let r := Polynomial.mapAlgHom (polynomialBasePlaneMap K a)
  let i := Spec.map (CommRingCat.ofHom r.toRingHom)
  have hr : Function.Surjective r :=
    Polynomial.map_surjective (polynomialBasePlaneMap K a).toRingHom
      (polynomialBasePlaneMap_surjective K a)
  have hDim : Algebra.trdeg K (Plane K) = (2 : Cardinal.{u}) := by
    rw [trdeg_polynomial_overField K (Polynomial K),Polynomial.trdeg_of_isDomain]
    norm_num
  obtain ⟨S,l,hl,hComp,hRange⟩ := exists_toricSurfaceOpenChartCompletion_overGround K g
    (toricPolynomialCylinderChart_ground K j) r hr hDim
  letI := S.integral
  letI := S.noetherian
  letI : IsOpenImmersion l := hl
  letI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hr
  let q := polynomialPlaneFiberPrime K b
  obtain ⟨v,hv⟩ := exists_principalOrder_on_factorialChart l q
    (polynomialPlaneFiberPrime_height K b)
  refine ⟨S,v,fun p => ?_⟩
  have h := toricSurfacePrincipalCycle_apply_chart_indicator K g i S l hComp hRange v q hv p
  rw [polynomialPlaneFiberPrime_image K φ] at h
  exact h

end

end Uniruledness.AbelianCover
