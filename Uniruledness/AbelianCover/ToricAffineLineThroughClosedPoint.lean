import Uniruledness.AbelianCover.ToricZeroChowDegree
import Uniruledness.AbelianCover.WallAffinePointPrincipalDivisor

/-!
# Affine lines joining closed points of a maximal toric chart
to the origin of that chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- Each maximal ideal of a finitely generated algebra over an
algebraically closed field is the kernel of a ground-field evaluation. -/
theorem affineFiniteType_closedPoint_evaluation (A : Type u) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (q : Spec (CommRingCat.of A)) (hq : IsClosed ({q} : Set (Spec (CommRingCat.of A)))) :
    ∃ φ : A →ₐ[K] K, RingHom.ker φ.toRingHom = q.asIdeal := by
  letI : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hq
  let B := A ⧸ q.asIdeal
  letI : Field B := Ideal.Quotient.field q.asIdeal
  letI : Algebra.FiniteType K B := Algebra.FiniteType.quotient K q.asIdeal
  have hft : (algebraMap K B).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hf : (algebraMap K B).Finite := RingHom.finite_of_algHom_finiteType_of_isJacobsonRing
    (algebraMap K B) (RingHom.id B) (by simpa using hft)
  letI : FiniteDimensional K B := RingHom.finite_algebraMap.mp hf
  let E : K ≃ₐ[K] B := AlgEquiv.ofBijective (Algebra.ofId K B)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let φ := E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K q.asIdeal)
  refine ⟨φ,?_⟩
  ext a
  change E.symm (Ideal.Quotient.mk q.asIdeal a) = 0 ↔ a ∈ q.asIdeal
  rw [← map_zero E.symm,E.symm.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

/-- The actual coefficient-ring point of the affine line with
coordinate c is given by polynomial evaluation at c. -/
theorem affineLineEvaluationPoint_ideal (c : K) :
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) (IsLocalRing.closedPoint K)).asIdeal =
      Ideal.span {Polynomial.X - Polynomial.C c} := by
  change Ideal.comap (Polynomial.evalRingHom c) (IsLocalRing.maximalIdeal K) = _
  rw [IsLocalRing.maximalIdeal_eq_bot,← RingHom.ker_eq_comap_bot,Polynomial.ker_evalRingHom]

theorem affineLineEvaluationPoint_zero :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) (IsLocalRing.closedPoint K) =
      wallChartOrigin K := by
  apply PrimeSpectrum.ext
  rw [affineLineEvaluationPoint_ideal]
  simp [wallChartOrigin]

theorem affineLineEvaluationPoint_one :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : K))) (IsLocalRing.closedPoint K) =
      affineLineOne K :=
  PrimeSpectrum.ext (affineLineEvaluationPoint_ideal K 1)

variable (i : MaximalChart)

private abbrev A := ChartRing K (chartFacets i)

/-- The straight affine line t ↦ t v in the actual maximal
toric chart's three polynomial coordinates. -/
def toricAffineLineRingMap (v : Fin 3 → K) : A K i →ₐ[K] Polynomial K :=
  (MvPolynomial.aeval (fun k => Polynomial.C (v k) * Polynomial.X)).comp (maximalChartRingEquiv K i).toAlgHom

/-- A nonzero direction gives a closed immersion of the affine line
into the chart, since a nonzero coordinate recovers the parameter. -/
theorem toricAffineLineRingMap_surjective (v : Fin 3 → K) (hv : ∃ k, v k ≠ 0) :
    Function.Surjective (toricAffineLineRingMap K i v) := by
  obtain ⟨k,hk⟩ := hv
  let E := maximalChartRingEquiv K i
  let r := toricAffineLineRingMap K i v
  let q : Polynomial K →ₐ[K] A K i :=
    Polynomial.aeval ((algebraMap K (A K i) ((v k)⁻¹)) * E.symm (MvPolynomial.X k))
  have h : r.comp q = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    change r (q Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X,map_mul,r.commutes]
    have hr : r (E.symm (MvPolynomial.X k)) = Polynomial.C (v k) * Polynomial.X := by
      change MvPolynomial.aeval _ (E (E.symm (MvPolynomial.X k))) = _
      rw [E.apply_symm_apply,MvPolynomial.aeval_X]
    rw [hr,Polynomial.algebraMap_eq,← mul_assoc,← map_mul,inv_mul_cancel₀ hk,map_one,one_mul]
  intro p
  exact ⟨q p,DFunLike.congr_fun h p⟩

/-- The point represented by evaluating the chart coordinates at zero
is its actual toric fixed point. -/
theorem toricFixedPoint_eq_originEvaluation :
    maximalChartInclusion K i
      (Spec.map (CommRingCat.ofHom (maximalChartOriginEvaluation K i).toRingHom)
        (IsLocalRing.closedPoint K)) = toricFixedPoint K i := by
  obtain ⟨e,_,he⟩ := maximalBoundaryIntersection_spec_with_origin K i
  have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ toricScheme K => f (IsLocalRing.closedPoint K)) he
  change boundaryIntersectionInclusion K (chartFacets i) (e.inv (IsLocalRing.closedPoint K)) = _ at h
  have hm : maximalChartInclusion K i
      (Spec.map (CommRingCat.ofHom (maximalChartOriginEvaluation K i).toRingHom)
        (IsLocalRing.closedPoint K)) ∈ Set.range (boundaryIntersectionInclusion K (chartFacets i)) :=
    ⟨e.inv (IsLocalRing.closedPoint K),h⟩
  rwa [maximalBoundaryIntersection_range] at hm

/-- The affine point of the line with parameter zero maps to the
actual toric fixed point. -/
theorem toricAffineLine_zero (v : Fin 3 → K) :
    maximalChartInclusion K i
      (Spec.map (CommRingCat.ofHom (toricAffineLineRingMap K i v).toRingHom) (wallChartOrigin K)) =
        toricFixedPoint K i := by
  let E := maximalChartRingEquiv K i
  let r := toricAffineLineRingMap K i v
  let p0 : Polynomial K →ₐ[K] K := Polynomial.aeval (0 : K)
  have hEval : p0.comp r = maximalChartOriginEvaluation K i := by
    have h : p0.comp (MvPolynomial.aeval (fun k => Polynomial.C (v k) * Polynomial.X)) =
        MvPolynomial.aeval (fun _ : Fin 3 => (0 : K)) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [p0]
    change (p0.comp (MvPolynomial.aeval _)).comp E.toAlgHom = _
    rw [h]
    rfl
  rw [← toricFixedPoint_eq_originEvaluation K i,← affineLineEvaluationPoint_zero K]
  have hSpec : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
      Spec.map (CommRingCat.ofHom r.toRingHom) =
      Spec.map (CommRingCat.ofHom (maximalChartOriginEvaluation K i).toRingHom) := by
    rw [← Spec.map_comp]
    exact congrArg (fun m : A K i →ₐ[K] K => Spec.map (CommRingCat.ofHom m.toRingHom)) hEval
  exact congrArg (maximalChartInclusion K i)
    (congrArg (fun m : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A K i)) =>
      m (IsLocalRing.closedPoint K)) hSpec)

/-- A closed chart point admits an affine line from its origin,
unless it already is that origin. -/
theorem exists_toricAffineLine_to_closedPoint (q : Spec (CommRingCat.of (A K i)))
    (hq : IsClosed ({q} : Set (Spec (CommRingCat.of (A K i)))))
    (hne : maximalChartInclusion K i q ≠ toricFixedPoint K i) :
    ∃ v : Fin 3 → K, (∃ k, v k ≠ 0) ∧
      Spec.map (CommRingCat.ofHom (toricAffineLineRingMap K i v).toRingHom) (affineLineOne K) = q := by
  let E := maximalChartRingEquiv K i
  letI : Algebra.FiniteType K (A K i) := Algebra.FiniteType.of_surjective E.symm.toAlgHom E.symm.surjective
  obtain ⟨φ,hφ⟩ := affineFiniteType_closedPoint_evaluation K (A K i) q hq
  let v (k : Fin 3) := φ (E.symm (MvPolynomial.X k))
  have hφ' : (MvPolynomial.aeval v).comp E.toAlgHom = φ := by
    have h : MvPolynomial.aeval v = φ.comp E.symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [v]
    rw [h]
    ext a
    simp [E]
  let r := toricAffineLineRingMap K i v
  let p1 : Polynomial K →ₐ[K] K := Polynomial.aeval (1 : K)
  have hEval : p1.comp r = φ := by
    rw [← hφ']
    have h : p1.comp (MvPolynomial.aeval (fun k => Polynomial.C (v k) * Polynomial.X)) =
        MvPolynomial.aeval v := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [p1]
    change (p1.comp (MvPolynomial.aeval _)).comp E.toAlgHom = _
    rw [h]
  have hqφ : Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint K) = q := by
    apply PrimeSpectrum.ext
    change Ideal.comap φ.toRingHom (IsLocalRing.maximalIdeal K) = q.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot,← RingHom.ker_eq_comap_bot,hφ]
  have hOne : Spec.map (CommRingCat.ofHom r.toRingHom) (affineLineOne K) = q := by
    rw [← affineLineEvaluationPoint_one K,← hqφ]
    have hSpec : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : K))) ≫
        Spec.map (CommRingCat.ofHom r.toRingHom) = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
      rw [← Spec.map_comp]
      exact congrArg (fun m : A K i →ₐ[K] K => Spec.map (CommRingCat.ofHom m.toRingHom)) hEval
    exact congrArg (fun m : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A K i)) =>
      m (IsLocalRing.closedPoint K)) hSpec
  refine ⟨v,?_,hOne⟩
  by_contra! hv
  have he : v = fun _ => 0 := funext hv
  have he' : φ = maximalChartOriginEvaluation K i := by
    rw [← hφ',he]
    rfl
  apply hne
  rw [← hqφ,he',toricFixedPoint_eq_originEvaluation K i]

end

end Uniruledness.AbelianCover
