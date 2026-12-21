import Uniruledness.AbelianCover.ClosedCurveAffineQuotient
import Uniruledness.AbelianCover.ToricSurfaceOpenChartCompletion

/-!
# Polynomial affine charts respecting the coefficient field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- An affine morphism arising from a ground-field algebra homomorphism
respects the structure morphisms. -/
theorem specMap_algHom_comp_ground {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (r : A →ₐ[K] B) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun h : K →+* B => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext r.commutes)

/-- A polynomial affine chart of the actual toric scheme, with two
base variables and one projection variable. -/
def toricPolynomialCylinderChart (i : MaximalChart) :
    Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 2) K))) ⟶ toricScheme K :=
  let E := (maximalChartRingEquiv K i).trans (MvPolynomial.finSuccEquiv K 2)
  let k : Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 2) K))) ⟶ faceScheme K (chartFacets i) :=
    Spec.map (CommRingCat.ofHom E.toRingHom)
  k ≫ maximalChartInclusion K i

instance toricPolynomialCylinderChart_isOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (toricPolynomialCylinderChart K i) := by
  let E := (maximalChartRingEquiv K i).trans (MvPolynomial.finSuccEquiv K 2)
  letI : IsIso (CommRingCat.ofHom E.toRingHom) :=
    inferInstanceAs (IsIso E.toRingEquiv.toCommRingCatIso.hom)
  letI : IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i
  let k : Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 2) K))) ⟶ faceScheme K (chartFacets i) :=
    Spec.map (CommRingCat.ofHom E.toRingHom)
  letI : IsIso k := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom E.toRingHom)))
  exact inferInstanceAs (IsOpenImmersion (k ≫ maximalChartInclusion K i))

/-- The cylinder chart is over the coefficient field. -/
theorem toricPolynomialCylinderChart_ground (i : MaximalChart) :
    toricPolynomialCylinderChart K i ≫ toricStructureMap K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial (MvPolynomial (Fin 2) K)))) := by
  let E := (maximalChartRingEquiv K i).trans (MvPolynomial.finSuccEquiv K 2)
  let k : Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 2) K))) ⟶ faceScheme K (chartFacets i) :=
    Spec.map (CommRingCat.ofHom E.toRingHom)
  change (k ≫ maximalChartInclusion K i) ≫ toricStructureMap K = _
  rw [Category.assoc k,maximalChartInclusion_comp_structureMap,faceStructureMap]
  exact specMap_algHom_comp_ground K E.toAlgHom

/-- The polynomial cylinder chart is the entire maximal chart, with
a change of affine coordinates. -/
theorem toricPolynomialCylinderChart_range (i : MaximalChart) :
    Set.range (toricPolynomialCylinderChart K i) = Set.range (maximalChartInclusion K i) := by
  let E := (maximalChartRingEquiv K i).trans (MvPolynomial.finSuccEquiv K 2)
  let k : Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 2) K))) ⟶ faceScheme K (chartFacets i) :=
    Spec.map (CommRingCat.ofHom E.toRingHom)
  letI : IsIso (CommRingCat.ofHom E.toRingHom) :=
    inferInstanceAs (IsIso E.toRingEquiv.toCommRingCatIso.hom)
  letI : IsIso k := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom E.toRingHom)))
  change Set.range (fun x => maximalChartInclusion K i (k x)) = _
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨k p,rfl⟩
  · rintro ⟨p,rfl⟩
    refine ⟨inv k p,?_⟩
    have hEq := congrArg (fun f : faceScheme K (chartFacets i) ⟶ faceScheme K (chartFacets i) => f p)
      (IsIso.inv_hom_id k)
    exact congrArg (maximalChartInclusion K i) hEq

/-- On a toric affine chart defined over the ground field, a genuine
curve point has a prime quotient of transcendence degree one for the
ordinary quotient algebra structure. -/
theorem toricCurvePoint_affineQuotient_trdeg_one_overGround
    {A : Type u} [CommRing A] [Algebra K A]
    (j : Spec (CommRingCat.of A) ⟶ toricScheme K) [IsOpenImmersion j]
    (hj : j ≫ toricStructureMap K = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (p : Spec (CommRingCat.of A)) (hp : toricCurvePoint K (j p)) :
    Algebra.trdeg K (A ⧸ p.asIdeal) = 1 := by
  have h := toricCurvePoint_affineQuotient_trdeg_one p K j hp
  have hMap : (affinePrimeQuotientInclusion p ≫ j) ≫ toricStructureMap K =
      Spec.map (CommRingCat.ofHom (algebraMap K (A ⧸ p.asIdeal))) := by
    rw [Category.assoc,hj]
    exact specMap_algHom_comp_ground K (Ideal.Quotient.mkₐ K p.asIdeal)
  rw [hMap,Spec.preimage_map] at h
  exact h

/-- An integral affine surface over the ground field inside a toric
chart admits an actual proper integral closed surface completion. -/
theorem exists_toricSurfaceOpenChartCompletion_overGround
    {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B]
    (j : Spec (CommRingCat.of A) ⟶ toricScheme K) [IsOpenImmersion j]
    (hj : j ≫ toricStructureMap K = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (r : A →ₐ[K] B) (hr : Function.Surjective r)
    (hTr : Algebra.trdeg K B = (2 : Cardinal.{u})) :
    ∃ (S : ToricIntegralClosedSurface K) (l : Spec (CommRingCat.of B) ⟶ S.toScheme),
      IsOpenImmersion l ∧ l ≫ S.inclusion = Spec.map (CommRingCat.ofHom r.toRingHom) ≫ j ∧
      Set.range l = S.inclusion ⁻¹' Set.range j := by
  let i := Spec.map (CommRingCat.ofHom r.toRingHom)
  letI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hr
  apply exists_toricSurfaceOpenChartCompletion K j i
  have hMap : (i ≫ j) ≫ toricStructureMap K =
      Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    rw [Category.assoc,hj]
    exact specMap_algHom_comp_ground K r
  rw [hMap,Spec.preimage_map]
  exact hTr

end

end Uniruledness.AbelianCover
