import Uniruledness.AppendixA.HomogeneousQuotientGrading
import Uniruledness.AppendixA.ProjectiveClosedImmersion
import Uniruledness.AppendixA.ProjectiveCoordinateChart

/-!
# Projective hypersurfaces and their dehomogenized affine charts
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

noncomputable section

variable {I : Type u} [DecidableEq I] {R : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev G := MvPolynomial.homogeneousSubmodule I R
private abbrev A := MvPolynomial I R

variable {F : A (I := I) (R := R)} {d : ℕ} (hF : F.IsHomogeneous d)

/-- The homogeneous ideal of a single homogeneous equation. -/
def hypersurfaceIdeal : HomogeneousIdeal (G (I := I) (R := R)) :=
  ⟨Ideal.span {F}, Ideal.homogeneous_span _ _ (by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    exact ⟨d, hF⟩)⟩

private abbrev H := homogeneousQuotientGrade (G (I := I) (R := R)) (hypersurfaceIdeal hF)
private abbrev q := homogeneousQuotientGradedMap (G (I := I) (R := R)) (hypersurfaceIdeal hF)

private theorem q_surjective : Function.Surjective (q hF) :=
  homogeneousQuotientGradedMap_surjective _ _

/-- The closed subscheme defined by a homogeneous equation. -/
def projectiveHypersurface : Scheme.{u} := Proj (H hF)

/-- The closed immersion given by the homogeneous equation. -/
def projectiveHypersurfaceInclusion : projectiveHypersurface hF ⟶ polynomialProjectiveSpace I R :=
  Proj.map (q hF) (gradedSurjection_irrelevant_le _ (q_surjective hF))

instance : IsClosedImmersion (projectiveHypersurfaceInclusion hF) :=
  projMap_isClosedImmersion_of_surjective _ (q_surjective hF)

/-- The structure map is the restriction of that of the ambient projective space. -/
def projectiveHypersurfaceStructureMap : projectiveHypersurface hF ⟶ Spec (CommRingCat.of R) :=
  projectiveHypersurfaceInclusion hF ≫ polynomialProjectiveStructureMap I R

theorem projectiveHypersurfaceStructureMap_isProper [Finite I] :
    IsProper (projectiveHypersurfaceStructureMap hF) := by
  letI : IsProper (polynomialProjectiveStructureMap I R) := polynomialProjectiveStructureMap_isProper I R
  unfold projectiveHypersurfaceStructureMap
  infer_instance

variable (i : I)

private abbrev x := (MvPolynomial.X i : A (I := I) (R := R))
private abbrev D := MvPolynomial {j : I // j ≠ i} R
private abbrev δ := MvPolynomial.aeval (projectiveCoordinateAffineValue R i)

/-- Polynomial coordinate ring of the hypersurface in a standard affine chart. -/
abbrev hypersurfaceAffineRing := D i ⧸ Ideal.span {δ i F}

private abbrev W := Away (H hF) (q hF (x i))
private def evalAway : D i →+* W hF i :=
  (Away.map (q hF) (x i)).comp (projectiveCoordinateRingEquiv R i).toRingHom

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evalAway_dehomogenize (n : ℕ) (p : A (I := I) (R := R)) (hp : p.IsHomogeneous n) :
    evalAway hF i (δ i p) =
      Away.mk (H hF) ((q hF).map_mem (MvPolynomial.isHomogeneous_X R i)) n (q hF p)
        ((q hF).map_mem (by simpa using hp)) := by
  rw [evalAway, RingHom.comp_apply, projectiveCoordinateRingEquiv_dehomogenize, Away.map_mk]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evalAway_ker : RingHom.ker (evalAway hF i) = Ideal.span {δ i F} := by
  apply le_antisymm
  · intro a ha
    let e := projectiveCoordinateRingEquiv R i
    obtain ⟨n, p, hp, hRep⟩ := Away.mk_surjective (G (I := I) (R := R))
      (MvPolynomial.isHomogeneous_X R i) (e a)
    have hA : δ i p = a :=
      e.injective ((projectiveCoordinateRingEquiv_dehomogenize R i n p (by simpa using hp)).trans hRep.symm)
    have hz := RingHom.mem_ker.mp ha
    rw [← hA, evalAway_dehomogenize hF i n p (by simpa using hp)] at hz
    have hLift := congrArg (fun v : W hF i => v.val) hz
    rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk'] at hLift
    obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hLift
    obtain ⟨k, hk⟩ := t.property
    rw [← hk, ← map_pow, ← map_mul] at ht
    have hMem : x i ^ k * p ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp ht
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hMem
    have hi : δ i (x i) = 1 := by
      simp [x, δ, projectiveCoordinateAffineValue]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨δ i b, ?_⟩
    simpa only [map_mul, map_pow, hi, one_pow, one_mul, hA] using congrArg (δ i) hb
  · apply Ideal.span_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    apply RingHom.mem_ker.mpr
    rw [evalAway_dehomogenize]
    have hz : q hF F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.val_zero, hz]
    exact Localization.mk_zero _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The graded localization is the actual polynomial quotient by the
dehomogenized equation, with its scheme multiplicities. -/
def hypersurfaceAffineRingEquiv :
    hypersurfaceAffineRing (F := F) i ≃+* W hF i := by
  let φ := evalAway hF i
  have hφ : Function.Surjective φ :=
    (gradedSurjection_away (q hF) (q_surjective hF) (MvPolynomial.isHomogeneous_X R i)).comp
      (projectiveCoordinateRingEquiv R i).surjective
  let ψ := Ideal.Quotient.lift (Ideal.span {δ i F}) φ
    (fun a ha => RingHom.mem_ker.mp (evalAway_ker hF i ▸ ha))
  refine RingEquiv.ofBijective ψ ⟨?_, ?_⟩
  · apply RingHom.injective_iff_ker_eq_bot.mpr
    apply Ideal.eq_bot_iff.mpr
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← evalAway_ker hF i]
    exact ha
  · intro y
    obtain ⟨a, rfl⟩ := hφ y
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

end

end Uniruledness.AppendixA
