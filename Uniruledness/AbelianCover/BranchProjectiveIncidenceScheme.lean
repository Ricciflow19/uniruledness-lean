import Uniruledness.AbelianCover.BranchProjectiveIncidence
import Uniruledness.AppendixA.HomogeneousPolynomialAffineChart
import Uniruledness.AppendixA.HomogeneousQuotientGrading
import Uniruledness.AppendixA.ProjectiveClosedImmersion
import Uniruledness.AppendixA.ProjectivePolynomialChart

/-!
# The projective branch incidence scheme over an affine base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace Uniruledness.AppendixA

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

/-- The affine chart whose fourth homogeneous coordinate is one. -/
def branchProjectiveFourthAffineInclusion :
    Spec (CommRingCat.of (MvPolynomial (Fin 3) R)) ⟶ branchProjectiveSpace R :=
  (projectiveFourthChartIso R).inv ≫ (Proj.basicOpen (G R) (MvPolynomial.X 3)).ι

instance : IsOpenImmersion (branchProjectiveFourthAffineInclusion R) := by
  let e := projectiveFourthChartIso R
  letI : IsIso e.inv := e.isIso_inv
  exact inferInstanceAs (IsOpenImmersion (e.inv ≫ (Proj.basicOpen (G R) (MvPolynomial.X 3)).ι))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchProjectiveFourthAffineInclusion_comp_structureMap :
    branchProjectiveFourthAffineInclusion R ≫ branchProjectiveStructureMap R =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 3) R))) := by
  let e := projectiveFourthChartRingEquiv R
  let E := Proj.basicOpenIsoSpec (G R) (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X _ _)
    (by decide : 0 < 1)
  let M := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have hE : E.inv ≫ (Proj.basicOpen (G R) (MvPolynomial.X 3)).ι =
      Proj.awayι (G R) (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1) :=
    Proj.basicOpenIsoSpec_inv_ι _ _ _ _
  have hM : M.inv = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl
  change ((M.inv ≫ E.inv) ≫ (Proj.basicOpen (G R) (MvPolynomial.X 3)).ι) ≫ _ = _
  simp only [Category.assoc]
  rw [← Category.assoc E.inv, hE,
    branchProjectiveStructureMap, Proj.awayι_toSpecZero_assoc, hM, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change e.symm (polynomialQuotientVertexConstant (GradedRingHom.id (G R)) r) = _
  have h : e (algebraMap R (MvPolynomial (Fin 3) R) r) =
      polynomialQuotientVertexConstant (GradedRingHom.id (G R)) r :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [← h, e.symm_apply_apply]
  rfl

/-- A permutation of projective coordinates preserves the grading. -/
def branchProjectiveRelabelGradedMap (π : Equiv.Perm (Fin 4)) : G R →+*ᵍ G R where
  __ := (MvPolynomial.renameEquiv R π).toRingHom
  map_mem := by
    intro n f hf
    exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hf

/-- The projective automorphism induced by permuting the coordinates. -/
def branchProjectiveRelabelIso (π : Equiv.Perm (Fin 4)) :
    branchProjectiveSpace R ≅ branchProjectiveSpace R :=
  projIsoOfGradedBijective (branchProjectiveRelabelGradedMap R π) (MvPolynomial.renameEquiv R π).bijective

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectiveRelabelIso_comp_structureMap (π : Equiv.Perm (Fin 4)) :
    (branchProjectiveRelabelIso R π).hom ≫ branchProjectiveStructureMap R =
      branchProjectiveStructureMap R := by
  let f := branchProjectiveRelabelGradedMap R π
  change Proj.map f _ ≫ Proj.toSpecZero (G R) ≫ Spec.map (CommRingCat.ofHom (coefficientInDegreeZero R)) = _
  rw [← Category.assoc, projMap_comp_toSpecZero, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, branchProjectiveStructureMap]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  exact MvPolynomial.rename_C π r

/-- The standard affine open with denominator indexed by the image of the
fourth coordinate under the chosen permutation. -/
def branchProjectiveCoordinateAffineInclusion (π : Equiv.Perm (Fin 4)) :
    Spec (CommRingCat.of (MvPolynomial (Fin 3) R)) ⟶ branchProjectiveSpace R :=
  branchProjectiveFourthAffineInclusion R ≫ (branchProjectiveRelabelIso R π.symm).hom

instance (π : Equiv.Perm (Fin 4)) : IsOpenImmersion (branchProjectiveCoordinateAffineInclusion R π) := by
  unfold branchProjectiveCoordinateAffineInclusion
  infer_instance

theorem branchProjectiveCoordinateAffineInclusion_comp_structureMap (π : Equiv.Perm (Fin 4)) :
    branchProjectiveCoordinateAffineInclusion R π ≫ branchProjectiveStructureMap R =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 3) R))) := by
  rw [branchProjectiveCoordinateAffineInclusion, Category.assoc, branchProjectiveRelabelIso_comp_structureMap,
    branchProjectiveFourthAffineInclusion_comp_structureMap]

variable {F : Type u} [Field F] [Algebra R F]

private def branchPointEvaluation (w : Fin 4 → F) :
    MvPolynomial (Fin 4) R →+* Γ(Spec (CommRingCat.of F), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap R F) w)

private theorem branchPointEvaluation_X (w : Fin 4 → F) (i : Fin 4) :
    branchPointEvaluation R w (MvPolynomial.X i) = (Scheme.ΓSpecIso (CommRingCat.of F)).inv (w i) := by
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).inv (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem branchPointEvaluation_irrelevant (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    (HomogeneousIdeal.irrelevant (G R)).toIdeal.map (branchPointEvaluation R w) = ⊤ := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin 4) R) ∈ HomogeneousIdeal.irrelevant (G R) := by
    have hOne : (MvPolynomial.X i : MvPolynomial (Fin 4) R) ∈ G R 1 := MvPolynomial.isHomogeneous_X _ _
    simp [-ZeroMemClass.coe_eq_zero, DirectSum.decompose_of_mem_ne (G R) hOne (by decide : 0 ≠ 1)]
  have hUnit : IsUnit (branchPointEvaluation R w (MvPolynomial.X i)) := by
    rw [branchPointEvaluation_X]
    exact (isUnit_iff_ne_zero.mpr hi).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hX) hUnit

/-- The point of projective space given by a nonzero homogeneous coordinate
vector over the extension field. -/
def branchProjectivePoint (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    Spec (CommRingCat.of F) ⟶ branchProjectiveSpace R :=
  Proj.fromOfGlobalSections (G R) (branchPointEvaluation R w) (branchPointEvaluation_irrelevant R w hi)

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectivePoint_preimage_coordinateOpen (w : Fin 4 → F)
    {i j : Fin 4} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    branchProjectivePoint R w hi ⁻¹ᵁ Proj.basicOpen (G R) (MvPolynomial.X j) = ⊤ := by
  rw [branchProjectivePoint, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
    (by decide : 0 < 1) (MvPolynomial.isHomogeneous_X _ _), branchPointEvaluation_X]
  exact Scheme.basicOpen_of_isUnit _ ((isUnit_iff_ne_zero.mpr hj).map
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom)

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectivePoint_comp_structureMap (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    branchProjectivePoint R w hi ≫ branchProjectiveStructureMap R =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
  unfold branchProjectivePoint branchProjectiveStructureMap
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc]
  change (Spec (CommRingCat.of F)).isoSpec.hom ≫ _ = _
  rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let e := Scheme.ΓSpecIso (CommRingCat.of F)
  change e.hom (e.inv (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.C r))) = algebraMap R F r
  rw [MvPolynomial.eval₂Hom_C]
  exact ConcreteCategory.congr_hom e.inv_hom_id _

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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fourth standard affine open over a base where the fourth branch
section is a unit has the normalized cubic coordinate ring. -/
def branchIncidenceFourthChartRingEquiv (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) :
    BranchCubicQuotient s ≃+* PolynomialQuotientVertexAway (coordinateQuotient R s) := by
  let f := coordinateQuotient R s
  let Q := Q R s
  let C := BranchCubicQuotient s
  let x : Q := f (MvPolynomial.X 3)
  let W := Away (H R s) x
  let g : MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 3) R :=
    (MvPolynomial.aeval (branchIncidenceAffineCoordinate (R := R))).toRingHom
  let mk : MvPolynomial (Fin 3) R →+* C := Ideal.Quotient.mk _
  let d := mk.comp g
  have hD : (branchIncidenceIdeal s).toIdeal ≤ RingHom.ker d := by
    apply Ideal.span_le.mpr
    rintro _ ⟨ij, rfl⟩
    apply RingHom.mem_ker.mpr
    change mk (g (branchIncidenceEquation s ij)) = 0
    rw [show g (branchIncidenceEquation s ij) = branchIncidenceAffineEquation s ij from
      branchIncidenceEquation_dehomogenize s ij]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← branchIncidenceAffineIdeal_eq s u hu]
    exact Ideal.subset_span (Set.mem_range_self ij)
  let l : Q →+* C := Ideal.Quotient.lift (branchIncidenceIdeal s).toIdeal d
    (fun p hp => RingHom.mem_ker.mp (hD hp))
  have hl (p : MvPolynomial (Fin 4) R) : l (f p) = d p := rfl
  have hLast : g (MvPolynomial.X 3) = 1 := by
    change MvPolynomial.aeval (branchIncidenceAffineCoordinate (R := R)) (MvPolynomial.X 3) = _
    rw [MvPolynomial.aeval_X, branchIncidenceAffineCoordinate_last]
  have hx : l x = 1 := by
    change l (f (MvPolynomial.X 3)) = _
    rw [hl]
    change mk (g (MvPolynomial.X 3)) = 1
    rw [hLast, map_one]
  have hxMul : l x * (1 : C) = 1 := by simpa only [mul_one] using hx
  let α : W →+* C := (Localization.awayLift l x
    (isUnit_iff_exists_inv.mpr ⟨1, hxMul⟩)).comp (algebraMap W (Localization.Away x))
  let e := polynomialQuotientVertexEval f
  have hRatio (p : MvPolynomial (Fin 4) R) (n : ℕ) (hp : p.IsHomogeneous n) :
      α (e (g p)) = mk (g p) := by
    have h := polynomialQuotientVertexEval_dehomogenize f n p hp
    change e (g p) = _ at h
    rw [h]
    simp only [α, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    have hLift := Localization.awayLift_mk l x (f p) 1 hxMul n
    have hValue : l (f p) * (1 : C) ^ n = mk (g p) := by rw [one_pow, mul_one, hl]; rfl
    exact hLift.trans hValue
  have hComp : α.comp e = mk := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change α (e (MvPolynomial.C r)) = mk (MvPolynomial.C r)
      have h := hRatio (MvPolynomial.C r) 0 (MvPolynomial.isHomogeneous_C _ _)
      have hg : g (MvPolynomial.C r) = MvPolynomial.C r := by
        change MvPolynomial.aeval (branchIncidenceAffineCoordinate (R := R)) (MvPolynomial.C r) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hg] at h
      exact h
    · intro j
      change α (e (MvPolynomial.X j)) = mk (MvPolynomial.X j)
      have h := hRatio (MvPolynomial.X j.castSucc) 1 (MvPolynomial.isHomogeneous_X _ _)
      have hg : g (MvPolynomial.X j.castSucc) = MvPolynomial.X j := by
        change MvPolynomial.aeval (branchIncidenceAffineCoordinate (R := R)) (MvPolynomial.X j.castSucc) = _
        rw [MvPolynomial.aeval_X, branchIncidenceAffineCoordinate, Fin.lastCases_castSucc]
      rw [hg] at h
      exact h
  have hE : Ideal.span (Set.range (branchCubicRelation s)) ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [← branchIncidenceAffineEquation_last, ← branchIncidenceEquation_dehomogenize]
    change e (g (branchIncidenceEquation s (3, i.castSucc))) = 0
    have h := polynomialQuotientVertexEval_dehomogenize f 3 (branchIncidenceEquation s (3, i.castSucc))
      (branchIncidenceEquation_homogeneous s (3, i.castSucc))
    change e (g (branchIncidenceEquation s (3, i.castSucc))) = _ at h
    rw [h]
    have hZero : f (branchIncidenceEquation s (3, i.castSucc)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (3, i.castSucc)))
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.val_zero, hZero]
    exact Localization.mk_zero _
  let β : C →+* W := Ideal.Quotient.lift _ e (fun p hp => RingHom.mem_ker.mp (hE hp))
  have hInv : Function.LeftInverse α β := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun hComp p
  refine RingEquiv.ofBijective β ⟨hInv.injective, ?_⟩
  intro y
  obtain ⟨p, hp⟩ := polynomialQuotientVertexEval_surjective f (coordinateQuotient_surjective R s) y
  exact ⟨mk p, hp⟩

/-- The fourth standard open is the spectrum of the actual normalized equations. -/
def branchIncidenceFourthChartIso (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) :
    (Proj.basicOpen (H R s) (incidenceCoordinate R s 3)).toScheme ≅
      Spec (CommRingCat.of (BranchCubicQuotient s)) :=
  Proj.basicOpenIsoSpec (H R s) (incidenceCoordinate R s 3) (incidenceCoordinate_mem_one R s 3) (by decide) ≪≫
    Scheme.Spec.mapIso (branchIncidenceFourthChartRingEquiv R s u hu).toCommRingCatIso.op

theorem branchIncidenceFourthChartRingEquiv_algebraMap (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) (r : R) :
    branchIncidenceFourthChartRingEquiv R s u hu (algebraMap R (BranchCubicQuotient s) r) =
      polynomialQuotientVertexConstant (coordinateQuotient R s) r := by
  change polynomialQuotientVertexEval (coordinateQuotient R s) (MvPolynomial.C r) = _
  exact MvPolynomial.eval₂Hom_C _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The affine chart identification preserves its map to the coefficient spectrum. -/
theorem branchIncidenceFourthChartIso_comp_structureMap (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) :
    (branchIncidenceFourthChartIso R s u hu).inv ≫
        (Proj.basicOpen (H R s) (incidenceCoordinate R s 3)).ι ≫ branchIncidenceStructureMap R s =
      Spec.map (CommRingCat.ofHom (algebraMap R (BranchCubicQuotient s))) := by
  let E := branchIncidenceFourthChartRingEquiv R s u hu
  let F := Proj.basicOpenIsoSpec (H R s) (incidenceCoordinate R s 3)
    (incidenceCoordinate_mem_one R s 3) (by decide : 0 < 1)
  let M := Scheme.Spec.mapIso E.toCommRingCatIso.op
  have hF : F.inv ≫ (Proj.basicOpen (H R s) (incidenceCoordinate R s 3)).ι =
      Proj.awayι (H R s) (incidenceCoordinate R s 3)
        (incidenceCoordinate_mem_one R s 3) (by decide : 0 < 1) :=
    Proj.basicOpenIsoSpec_inv_ι _ _ _ _
  have hM : M.inv = Spec.map (CommRingCat.ofHom E.symm.toRingHom) := rfl
  change (M.inv ≫ F.inv) ≫ _ ≫ _ = _
  rw [Category.assoc M.inv, ← Category.assoc F.inv, hF, branchIncidenceStructureMap,
    Proj.awayι_toSpecZero_assoc, hM, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change E.symm (polynomialQuotientVertexConstant (coordinateQuotient R s) r) =
    algebraMap R (BranchCubicQuotient s) r
  rw [← branchIncidenceFourthChartRingEquiv_algebraMap R s u hu r, E.symm_apply_apply]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Where the fourth branch equation is invertible, the actual branch
algebra is the projective incidence scheme and embeds over the affine base. -/
theorem branchAlgebra_has_projectiveEmbedding (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) :
    ∃ j : Spec (CommRingCat.of (BranchAlgebra s)) ⟶ branchProjectiveSpace R,
      IsClosedImmersion j ∧ j ≫ branchProjectiveStructureMap R =
        Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra s))) := by
  have hsUnit : IsUnit (s 3) := hu.symm ▸ u.isUnit
  have hs : Ideal.span (Set.range s) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self 3)) hsUnit
  let T := Proj.basicOpen (H R s) (incidenceCoordinate R s 3)
  have ht : T = ⊤ := by
    change Proj.basicOpen (H R s) (incidenceCoordinate R s 3) = _
    rw [branchIncidence_coordinateOpen_eq_branchOpen R s hs]
    ext y
    change incidenceCoefficient R s (s 3) ∉ y.asHomogeneousIdeal ↔ y ∈ (⊤ : (branchIncidenceScheme R s).Opens)
    refine ⟨fun _ => trivial, fun _ hy => ?_⟩
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy (hsUnit.map (incidenceCoefficient R s)))
  letI : IsIso T.ι := by rw [ht, ← Scheme.topIso_hom]; infer_instance
  let E := branchCubicQuotientEquiv s u hu
  let p := (Scheme.Spec.mapIso E.toCommRingCatIso.op).hom
  let q := (branchIncidenceFourthChartIso R s u hu).inv
  let j := p ≫ q ≫ T.ι ≫ branchIncidenceInclusion R s
  letI : IsClosedImmersion (branchIncidenceInclusion R s) := branchIncidenceInclusion_isClosedImmersion R s
  letI : IsIso p := (Scheme.Spec.mapIso E.toCommRingCatIso.op).isIso_hom
  letI : IsIso q := (branchIncidenceFourthChartIso R s u hu).isIso_inv
  refine ⟨j, inferInstanceAs (IsClosedImmersion (p ≫ q ≫ T.ι ≫ branchIncidenceInclusion R s)), ?_⟩
  have hP : p = Spec.map (CommRingCat.ofHom E.toRingHom) := rfl
  change (p ≫ q ≫ T.ι ≫ branchIncidenceInclusion R s) ≫ _ = _
  simp only [Category.assoc, branchIncidenceInclusion_comp_structureMap]
  rw [branchIncidenceFourthChartIso_comp_structureMap, hP, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun r => E.commutes r)

end

end Uniruledness.AbelianCover
