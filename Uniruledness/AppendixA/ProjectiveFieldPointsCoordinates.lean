import Uniruledness.AppendixA.AffineExtensionFieldPoints
import Uniruledness.AppendixA.PolynomialProjectiveFieldPoint

/-!
# Homogeneous coordinates of the actual extension-field points of projective space
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I : Type u} [DecidableEq I] (R : Type u) [CommRing R]
variable {F : Type u} [Field F] [Algebra R F]

private abbrev A (i : I) := MvPolynomial {j : I // j ≠ i} R

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every geometric point given by nonzero homogeneous coordinates
lies precisely in the standard charts corresponding to nonzero entries. -/
theorem polynomialProjectivePoint_mem_coordinateRange_iff (w : I → F) {i : I} (hi : w i ≠ 0)
    (j : I) (x : Spec (CommRingCat.of F)) :
    polynomialProjectivePoint R w hi x ∈ (projectiveCoordinateInclusion R j).opensRange ↔ w j ≠ 0 := by
  let e : A R i →ₐ[R] F := MvPolynomial.aeval (fun k : {k : I // k ≠ i} => w k.val / w i)
  rw [polynomialProjectivePoint_eq_coordinateInclusion R w hi i hi, Scheme.Hom.comp_apply,
    projectiveCoordinateInclusion_opensRange]
  change Spec.map (CommRingCat.ofHom e.toRingHom) x ∈
    projectiveCoordinateInclusion R i ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X j) ↔ _
  rw [projectiveCoordinateInclusion_preimage]
  change e (projectiveCoordinateAffineValue R i j) ∉ (x : PrimeSpectrum F).asIdeal ↔ w j ≠ 0
  have h a : a ∉ (x : PrimeSpectrum F).asIdeal ↔ a ≠ 0 := by
    constructor
    · intro hn ha
      exact hn (ha.symm ▸ (x : PrimeSpectrum F).asIdeal.zero_mem)
    · intro ha hn
      exact (x : PrimeSpectrum F).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hn (isUnit_iff_ne_zero.mpr ha))
  rw [h]
  by_cases he : j = i
  · subst j
    rw [projectiveCoordinateAffineValue, dif_pos rfl, map_one]
    exact iff_of_true one_ne_zero hi
  · rw [projectiveCoordinateAffineValue, dif_neg he]
    have hEval : e (MvPolynomial.X ⟨j, he⟩) = w j / w i := MvPolynomial.aeval_X _ _
    rw [hEval]
    exact ⟨fun hn hz => hn (by simp [hz]), fun hn => div_ne_zero hn hi⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every extension-field point of the actual projective scheme
has homogeneous coordinates, with one coordinate normalized to one. -/
theorem exists_polynomialProjectivePoint_eq
    (x : Spec (CommRingCat.of F) ⟶ polynomialProjectiveSpace I R)
    (hx : x ≫ polynomialProjectiveStructureMap I R =
      Spec.map (CommRingCat.ofHom (algebraMap R F))) :
    ∃ (w : I → F) (i : I) (hi : w i ≠ 0), w i = 1 ∧ polynomialProjectivePoint R w hi = x := by
  let c := IsLocalRing.closedPoint F
  obtain ⟨i, y, hy⟩ := (polynomialProjectiveOpenCover I R).exists_eq (x c)
  let j := projectiveCoordinateInclusion R i
  have hR : Set.range x ⊆ Set.range j := by
    rintro _ ⟨s, rfl⟩
    have hs : s = c := Subsingleton.elim _ _
    exact ⟨y, hy.trans (congrArg x hs).symm⟩
  let l := IsOpenImmersion.lift j x hR
  have hl : l ≫ j = x := IsOpenImmersion.lift_fac _ _ _
  have hL : l ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A R i))) =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
    have hJ : Spec.map (CommRingCat.ofHom (algebraMap R (A R i))) =
        j ≫ polynomialProjectiveStructureMap I R :=
      (projectiveCoordinateInclusion_comp_structureMap R i).symm
    rw [hJ, ← Category.assoc, hl, hx]
  let E := affineExtensionFieldPointEquiv R F (A R i)
  let e := E ⟨l, hL⟩
  let w (k : I) : F := if h : k = i then 1 else e (MvPolynomial.X ⟨k, h⟩)
  have hi : w i = 1 := by simp [w]
  let hOne : w i ≠ 0 := hi.symm ▸ one_ne_zero
  refine ⟨w, i, hOne, hi, ?_⟩
  have hE : MvPolynomial.aeval (fun k : {k : I // k ≠ i} => w k.val / w i) = e := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [MvPolynomial.aeval_X, hi, div_one]
    exact dif_neg k.property
  rw [polynomialProjectivePoint_eq_coordinateInclusion R w hOne i hOne, hE]
  calc
    _ = (E.symm e).val ≫ j := by rw [affineExtensionFieldPointEquiv_symm_val]
    _ = l ≫ j := by rw [Equiv.symm_apply_apply]
    _ = x := hl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous vectors define the same geometric point exactly when
they differ by a nonzero scalar. -/
theorem polynomialProjectivePoint_eq_iff_scalar
    (v w : I → F) {i j : I} (hi : v i ≠ 0) (hj : w j ≠ 0) :
    polynomialProjectivePoint R v hi = polynomialProjectivePoint R w hj ↔
      ∃ a : F, a ≠ 0 ∧ ∀ k : I, w k = a * v k := by
  constructor
  · intro h
    let s := IsLocalRing.closedPoint F
    have hwi : w i ≠ 0 := by
      apply (polynomialProjectivePoint_mem_coordinateRange_iff R w hj i s).mp
      rw [← h]
      exact (polynomialProjectivePoint_mem_coordinateRange_iff R v hi i s).mpr hi
    have hV := polynomialProjectivePoint_eq_coordinateInclusion R v hi i hi
    have hW := polynomialProjectivePoint_eq_coordinateInclusion R w hj i hwi
    rw [hV, hW] at h
    have hA := Spec.map_injective ((cancel_mono (projectiveCoordinateInclusion R i)).mp h)
    refine ⟨w i / v i, div_ne_zero hwi hi, fun k => ?_⟩
    by_cases hk : k = i
    · subst k
      field_simp
    · let t : {k : I // k ≠ i} := ⟨k, hk⟩
      have hRatio := ConcreteCategory.congr_hom hA (MvPolynomial.X t)
      change MvPolynomial.aeval _ (MvPolynomial.X t) = MvPolynomial.aeval _ (MvPolynomial.X t) at hRatio
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hRatio
      change v k / v i = w k / w i at hRatio
      calc
        w k = (v k / v i) * w i := (div_eq_iff hwi).mp hRatio.symm
        _ = (w i / v i) * v k := by ring
  · rintro ⟨a, ha, h⟩
    have hwi : w i ≠ 0 := (h i).symm ▸ mul_ne_zero ha hi
    rw [polynomialProjectivePoint_eq_coordinateInclusion R v hi i hi,
      polynomialProjectivePoint_eq_coordinateInclusion R w hj i hwi]
    have hA : MvPolynomial.aeval (R := R) (fun k : {k : I // k ≠ i} => v k.val / v i) =
        MvPolynomial.aeval (R := R) (fun k : {k : I // k ≠ i} => w k.val / w i) := by
      apply MvPolynomial.algHom_ext
      intro k
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, h k.val, h i]
      field_simp
    rw [hA]

end

end Uniruledness.AppendixA
