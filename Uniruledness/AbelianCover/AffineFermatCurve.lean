import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The smooth affine charts of a Fermat plane cubic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Algebra MvPolynomial
open scoped BigOperators

noncomputable section

universe u v

variable (K : Type u) [Field K] [CharZero K]

section Equation

variable (J : Type v) [Fintype J]

/-- The equation of the Fermat cubic in a standard chart. -/
def affineFermatEquation : MvPolynomial J K := 1 + ∑ j, X j ^ 3

/-- The affine coordinate ring, retaining the cubic equation itself. -/
abbrev AffineFermatRing := MvPolynomial J K ⧸ Ideal.span {affineFermatEquation K J}

end Equation

variable (J : Type u) [Fintype J]

private abbrev q : MvPolynomial J K →ₐ[K] AffineFermatRing K J :=
  Ideal.Quotient.mkₐ K _

private abbrev S := AffineFermatRing K J

variable [DecidableEq J]

private def affineFermatPresentation (j : J) :
    PreSubmersivePresentation K (S K J) J Unit where
  __ := Generators.ofAlgHom (q K J) (Ideal.Quotient.mkₐ_surjective K _)
  relation _ := affineFermatEquation K J
  span_range_relation_eq_ker := by
    rw [Generators.ker_ofAlgHom]
    calc
      _ = Ideal.span {affineFermatEquation K J} := by
        congr 1
        ext p
        simp
      _ = _ := (Ideal.Quotient.mkₐ_ker K _).symm
  map _ := j
  map_inj _ _ _ := Subsingleton.elim _ _

private theorem affineFermatEquation_pderiv (j : J) :
    pderiv j (affineFermatEquation K J) = 3 * (X j : MvPolynomial J K) ^ 2 := by
  rw [affineFermatEquation, map_add, map_sum]
  simp only [Derivation.map_one_eq_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp [pderiv_pow, mul_comm]
  · intro k _ hk
    simp [pderiv_pow, pderiv_X_of_ne (Ne.symm hk), hk]
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem affineFermatPresentation_jacobian (j : J) :
    (affineFermatPresentation K J j).jacobian =
      q K J (3 * (X j : MvPolynomial J K) ^ 2) := by
  let P := affineFermatPresentation K J j
  let z := 3 * (X j : MvPolynomial J K) ^ 2
  have hM : P.jacobiMatrix = Matrix.diagonal (fun _ : Unit => z) := by
    apply Matrix.ext
    intro a b
    cases a
    cases b
    rw [P.jacobiMatrix_apply, Matrix.diagonal_apply_eq]
    exact affineFermatEquation_pderiv K J j
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hM, Matrix.det_diagonal]
  change MvPolynomial.aeval ((q K J) ∘ X) _ = _
  rw [← MvPolynomial.aeval_unique (q K J)]
  change q K J (∏ _ : Unit, z) = q K J z
  congr 1
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem affineFermatJacobian_span :
    Ideal.span (Set.range fun j => (affineFermatPresentation K J j).jacobian) = ⊤ := by
  let x (j : J) := q K J (X j)
  let t (j : J) := (affineFermatPresentation K J j).jacobian
  let I := Ideal.span (Set.range t)
  have ht (j : J) : t j = 3 * x j ^ 2 := by
    change (affineFermatPresentation K J j).jacobian = 3 * q K J (X j) ^ 2
    rw [affineFermatPresentation_jacobian, map_mul, map_pow]
    rw [show q K J (3 : MvPolynomial J K) = 3 from map_natCast (q K J) 3]
  have he : 1 + ∑ j, x j ^ 3 = 0 := by
    have hz : q K J (affineFermatEquation K J) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [affineFermatEquation, map_add, map_one, map_sum, map_pow] using hz
  have hs : ∑ j, x j ^ 3 = -1 := by
    calc
      _ = (1 + ∑ j, x j ^ 3) - 1 := by ring
      _ = -1 := by rw [he, zero_sub]
  have hSum : ∑ j, x j * t j ∈ I :=
    I.sum_mem fun j _ => I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j))
  have hNeg : ∑ j, x j * t j = algebraMap K (S K J) (-3) := by
    calc
      _ = ∑ j, 3 * x j ^ 3 := Finset.sum_congr rfl (fun j _ => by rw [ht]; ring)
      _ = _ := by
        rw [← Finset.mul_sum, hs, map_neg,
          show algebraMap K (S K J) (3 : K) = 3 from map_natCast (algebraMap K (S K J)) 3]
        ring
  rw [hNeg] at hSum
  exact Ideal.eq_top_of_isUnit_mem _ hSum
    ((isUnit_iff_ne_zero.mpr (by norm_num : (-3 : K) ≠ 0)).map (algebraMap K (S K J)))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each affine Fermat plane chart is smooth of relative dimension one.
Its two partial derivatives generate the unit ideal, and localizing
at either partial derivative gives a submersive presentation. -/
theorem affineFermatRing_smoothOfRelativeDimension (hJ : Fintype.card J = 2) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (AffineFermatRing K J)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  let t (j : J) := (affineFermatPresentation K J j).jacobian
  refine RingHom.locally_of_exists (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1))
    (algebraMap K (S K J)) t (affineFermatJacobian_span K J)
    (fun j => Localization.Away (t j)) ?_
  intro j
  let T := Localization.Away (t j)
  let P := affineFermatPresentation K J j
  let Q := PreSubmersivePresentation.localizationAway T (t j)
  have hUnit : IsUnit (algebraMap (S K J) T (t j)) := IsLocalization.Away.algebraMap_isUnit _
  have hJaco : IsUnit (Q.comp P).jacobian := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def]
    change IsUnit (algebraMap (S K J) T (t j) * Q.jacobian)
    exact hUnit.mul ((PreSubmersivePresentation.localizationAway_jacobian (S := T) (t j)).symm ▸ hUnit)
  let C : SubmersivePresentation K T (Unit ⊕ J) (Unit ⊕ Unit) := ⟨Q.comp P, hJaco⟩
  have hDim : C.dimension = 1 := by
    change (Q.comp P).dimension = 1
    rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
    simp [Presentation.dimension, Nat.card_eq_fintype_card, hJ]
  rw [← IsScalarTower.algebraMap_eq K (S K J) T]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
    (C.isStandardSmoothOfRelativeDimension hDim)

/-- The Fermat chart has a ground-field point with one coordinate equal
to minus one and the rest zero. -/
def affineFermatPoint (j : J) : AffineFermatRing K J →ₐ[K] K := by
  let v (k : J) : K := if k = j then -1 else 0
  let e : MvPolynomial J K →ₐ[K] K := MvPolynomial.aeval v
  have h : e (affineFermatEquation K J) = 0 := by
    simp only [e, affineFermatEquation, map_add, map_one, map_sum, map_pow, MvPolynomial.aeval_X]
    rw [Finset.sum_eq_single j]
    · norm_num [v]
    · intro k _ hk
      simp [v, hk]
    · simp
  have hKer : Ideal.span {affineFermatEquation K J} ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    have he : a = affineFermatEquation K J := ha
    subst a
    exact RingHom.mem_ker.mpr h
  exact Ideal.Quotient.liftₐ _ e (fun a ha => RingHom.mem_ker.mp (hKer ha))

theorem affineFermatPoint_coordinate (j : J) :
    affineFermatPoint K J j (Ideal.Quotient.mk (Ideal.span {affineFermatEquation K J}) (X j)) = -1 := by
  change MvPolynomial.aeval (fun k : J => if k = j then (-1 : K) else 0) (X j) = _
  rw [MvPolynomial.aeval_X, if_pos rfl]

end

end Uniruledness.AbelianCover
