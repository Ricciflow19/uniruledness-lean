import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Uniruledness.AppendixA.ToricProjectiveModel
import Uniruledness.AppendixA.ProjectiveClosedImmersion

/-!
# The homogeneous polynomial presentation of the toric scheme
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

abbrev toricPolynomialGrading :=
  MvPolynomial.homogeneousSubmodule ToricHomogeneousIndex R

private noncomputable def toricCoordinateEval :
    MvPolynomial ToricHomogeneousIndex R →ₐ[R] ToricHomogeneousRing R :=
  MvPolynomial.aeval (toricHomogeneousMonomial R)

private theorem toricCoordinateEval_mem_grade {n : ℕ} {p : MvPolynomial ToricHomogeneousIndex R}
    (hp : p ∈ toricPolynomialGrading R n) :
    toricCoordinateEval R p ∈ toricHomogeneousGrading R n := by
  classical
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hdeg : d.degree = n := by
    change p.IsHomogeneous n at hp
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  have hprod := SetLike.prod_pow_mem_graded (toricHomogeneousGrading R)
    (fun _ : ToricHomogeneousIndex ↦ (1 : ℕ)) (toricHomogeneousMonomial R)
    (F := d.support) d (fun i _ ↦ toricHomogeneousMonomial_mem_gradeOne R i)
  rw [toricCoordinateEval, MvPolynomial.aeval_monomial]
  have h0 : algebraMap R (ToricHomogeneousRing R) (p.coeff d) ∈ toricHomogeneousGrading R 0 :=
    (toricHomogeneousConstant R (p.coeff d)).property
  have hP : d.prod (fun i k ↦ toricHomogeneousMonomial R i ^ k) ∈ toricHomogeneousGrading R n := by
    rw [← hdeg, Finsupp.degree_apply]
    simpa only [Finsupp.prod, nsmul_eq_mul, mul_one, Nat.cast_id] using hprod
  simpa only [zero_add] using SetLike.mul_mem_graded h0 hP

/-- Polynomial variables map to the designated homogeneous coordinates. -/
noncomputable def toricPolynomialQuotient :
    toricPolynomialGrading R →+*ᵍ toricHomogeneousGrading R where
  __ := (toricCoordinateEval R).toRingHom
  map_mem := toricCoordinateEval_mem_grade R

theorem toricPolynomialQuotient_surjective : Function.Surjective (toricPolynomialQuotient R) := by
  intro a
  have h : a ∈ Algebra.adjoin (toricHomogeneousGrading R 0)
      (Set.range (toricHomogeneousMonomial R)) := by
    rw [toricHomogeneousMonomials_generate]
    trivial
  change ∃ p, toricCoordinateEval R p = a
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  | algebraMap r =>
    obtain ⟨c, rfl⟩ := (toricHomogeneousGradeZeroEquiv R).surjective r
    exact ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ _⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨p, rfl⟩ := ihx
    obtain ⟨q, rfl⟩ := ihy
    exact ⟨p + q, map_add _ _ _⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨p, rfl⟩ := ihx
    obtain ⟨q, rfl⟩ := ihy
    exact ⟨p * q, map_mul _ _ _⟩

theorem toricHomogeneousIndex_card : Fintype.card ToricHomogeneousIndex = 32 := by decide

/-- The projective space with the finite set of homogeneous toric coordinates. -/
noncomputable def toricAmbientProjectiveSpace : Scheme.{u} :=
  Proj (toricPolynomialGrading R)

/-- The embedding of the abstract toric scheme into the projective space of its coordinate generators. -/
noncomputable def toricProjectiveEmbedding : toricScheme R ⟶ toricAmbientProjectiveSpace R :=
  (toricProjectiveModelIso R).hom ≫ Proj.map (toricPolynomialQuotient R)
    (gradedSurjection_irrelevant_le _ (toricPolynomialQuotient_surjective R))

theorem toricProjectiveEmbedding_isClosedImmersion :
    IsClosedImmersion (toricProjectiveEmbedding R) := by
  let f : toricProjectiveModel R ⟶ toricAmbientProjectiveSpace R :=
    Proj.map (toricPolynomialQuotient R)
      (gradedSurjection_irrelevant_le _ (toricPolynomialQuotient_surjective R))
  change IsClosedImmersion ((toricProjectiveModelIso R).hom ≫ f)
  apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    (toricProjectiveModelIso R).hom f).mpr
  exact projMap_isClosedImmersion_of_surjective _ (toricPolynomialQuotient_surjective R)

/-- The constant coefficient map into the degree-zero polynomial ring. -/
noncomputable def toricPolynomialConstant : R →+* toricPolynomialGrading R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

/-- The structure morphism of the ambient projective space. -/
noncomputable def toricAmbientProjectiveStructureMap :
    toricAmbientProjectiveSpace R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (toricPolynomialGrading R) ≫
    Spec.map (CommRingCat.ofHom (toricPolynomialConstant R))

set_option backward.isDefEq.respectTransparency false in
/-- The projective embedding is a morphism over the coefficient spectrum. -/
theorem toricProjectiveEmbedding_comp_structureMap :
    toricProjectiveEmbedding R ≫ toricAmbientProjectiveStructureMap R = toricStructureMap R := by
  have he : (toricPolynomialQuotient R).gradedZeroRingHom.comp (toricPolynomialConstant R) =
      toricHomogeneousConstant R := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact MvPolynomial.aeval_C _ _
  unfold toricProjectiveEmbedding toricAmbientProjectiveStructureMap
  rw [Category.assoc, ← Category.assoc (Proj.map _ _) (Proj.toSpecZero _), projMap_comp_toSpecZero,
    Category.assoc (Proj.toSpecZero _), ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  exact toricProjectiveModelIso_comp_structureMap R

end Uniruledness.AppendixA
