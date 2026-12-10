import Uniruledness.AbelianCover.BranchProjectiveIncidence
import Uniruledness.AppendixA.HomogeneousQuotientGrading
import Uniruledness.AppendixA.ProjectiveClosedImmersion

/-!
# The projective branch incidence scheme over an affine base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R
private abbrev Q (s : Fin 4 → R) := MvPolynomial (Fin 4) R ⧸ (branchIncidenceIdeal s).toIdeal
private abbrev H (s : Fin 4 → R) := homogeneousQuotientGrade (G R) (branchIncidenceIdeal s)

/-- Projective three-space over the affine coefficient ring. -/
def branchProjectiveSpace : Scheme.{u} := Proj (G R)

/-- The projective incidence equations cut out a scheme over the affine base. -/
def branchIncidenceScheme (s : Fin 4 → R) : Scheme.{u} :=
  Proj (homogeneousQuotientGrade (G R) (branchIncidenceIdeal s))

private def coordinateQuotient (s : Fin 4 → R) :
    G R →+*ᵍ H R s :=
  homogeneousQuotientGradedMap (G R) (branchIncidenceIdeal s)

private theorem coordinateQuotient_surjective (s : Fin 4 → R) :
    Function.Surjective (coordinateQuotient R s) :=
  homogeneousQuotientGradedMap_surjective (G R) (branchIncidenceIdeal s)

/-- The projective incidence scheme embeds in projective three-space. -/
def branchIncidenceInclusion (s : Fin 4 → R) :
    branchIncidenceScheme R s ⟶ branchProjectiveSpace R :=
  Proj.map (coordinateQuotient R s)
    (gradedSurjection_irrelevant_le _ (coordinateQuotient_surjective R s))

theorem branchIncidenceInclusion_isClosedImmersion (s : Fin 4 → R) :
    IsClosedImmersion (branchIncidenceInclusion R s) :=
  projMap_isClosedImmersion_of_surjective _ (coordinateQuotient_surjective R s)

private def coefficientInDegreeZero : R →+* G R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

/-- The structure maps are the maps from degree-zero constants. -/
def branchProjectiveStructureMap : branchProjectiveSpace R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (G R) ≫ Spec.map (CommRingCat.ofHom (coefficientInDegreeZero R))

def branchIncidenceStructureMap (s : Fin 4 → R) :
    branchIncidenceScheme R s ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    ((coordinateQuotient R s).gradedZeroRingHom.comp (coefficientInDegreeZero R)))

set_option backward.isDefEq.respectTransparency false in
theorem branchIncidenceInclusion_comp_structureMap (s : Fin 4 → R) :
    branchIncidenceInclusion R s ≫ branchProjectiveStructureMap R = branchIncidenceStructureMap R s := by
  unfold branchIncidenceInclusion branchProjectiveStructureMap branchIncidenceStructureMap
  rw [← Category.assoc (Proj.map _ _) (Proj.toSpecZero _), projMap_comp_toSpecZero,
    Category.assoc (Proj.toSpecZero _), ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private def incidenceCoordinate (s : Fin 4 → R) (i : Fin 4) : Q R s :=
  coordinateQuotient R s (MvPolynomial.X i)

private def incidenceCoefficient (s : Fin 4 → R) : R →+* Q R s :=
  (coordinateQuotient R s).toRingHom.comp MvPolynomial.C

private theorem incidenceCoordinate_mem_one (s : Fin 4 → R) (i : Fin 4) :
    incidenceCoordinate R s i ∈ H R s 1 :=
  (coordinateQuotient R s).map_mem (MvPolynomial.isHomogeneous_X _ _)

private theorem incidenceCoordinate_generate (s : Fin 4 → R) :
    Algebra.adjoin (H R s 0) (Set.range (incidenceCoordinate R s)) = ⊤ := by
  let B := Algebra.adjoin (H R s 0) (Set.range (incidenceCoordinate R s))
  let q := coordinateQuotient R s
  apply top_unique
  intro u hu
  clear hu
  obtain ⟨p, rfl⟩ := coordinateQuotient_surjective R s u
  change q p ∈ B
  induction p using MvPolynomial.induction_on with
  | C a =>
      let t : H R s 0 := ⟨q (MvPolynomial.C a), q.map_mem (MvPolynomial.isHomogeneous_C _ _)⟩
      exact B.algebraMap_mem t
  | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact B.add_mem hp₁ hp₂
  | mul_X p i hp =>
      rw [map_mul]
      exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem branchIncidence_coordinateOpen_cover (s : Fin 4 → R) :
    (⨆ i, Proj.basicOpen (H R s) (incidenceCoordinate R s i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (H R s) (incidenceCoordinate R s)
    (fun i => ⟨1, incidenceCoordinate_mem_one R s i⟩) (incidenceCoordinate_generate R s)

/-- On the incidence scheme the (i)th projective coordinate is
nonzero exactly where the corresponding branch section is nonzero. -/
theorem branchIncidence_coordinateOpen_eq_branchOpen (s : Fin 4 → R)
    (hs : Ideal.span (Set.range s) = ⊤) (i : Fin 4) :
    Proj.basicOpen (H R s) (incidenceCoordinate R s i) =
      Proj.basicOpen (H R s) (incidenceCoefficient R s (s i)) := by
  ext x
  let P := x.asHomogeneousIdeal.toIdeal
  let q := coordinateQuotient R s
  let c := incidenceCoefficient R s
  let w := incidenceCoordinate R s
  change w i ∉ P ↔ c (s i) ∉ P
  letI hP : P.IsPrime := x.isPrime
  have hx : x ∈ ⨆ j, Proj.basicOpen (H R s) (w j) := by
    rw [branchIncidence_coordinateOpen_cover R s]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  have hw : ∃ j, w j ∉ P := ⟨j, hj⟩
  have hc : ∃ j, c (s j) ∉ P := by
    by_contra! h
    have hle : Ideal.span (Set.range s) ≤ P.comap c := Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact h j)
    rw [hs] at hle
    exact (Ideal.IsPrime.comap c : (P.comap c).IsPrime).ne_top (top_unique hle)
  have hEq (i j : Fin 4) : w j ^ 3 * c (s i) - w i ^ 3 * c (s j) ∈ P := by
    have hq : q (branchIncidenceEquation s (i, j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (i, j)))
    have h : w j ^ 3 * c (s i) - w i ^ 3 * c (s j) = 0 := by
      simpa [q, c, w, incidenceCoordinate, incidenceCoefficient, branchIncidenceEquation, mul_comm] using hq
    rw [h]
    exact P.zero_mem
  exact (branchIncidence_notMem_iff (c ∘ s) w P hP hEq hc hw i).symm

end

end Uniruledness.AbelianCover
