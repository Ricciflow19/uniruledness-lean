import Uniruledness.AbelianCover.ProjectiveFermatCurve
import Uniruledness.AppendixA.PolynomialProjectiveFieldPoint

/-!
# Common field-valued points in the Fermat cubic charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable (K : Type) [Field K] [CharZero K] {L : Type} [Field L] [Algebra K L]

private abbrev J (i : Fin 3) := {j : Fin 3 // j ≠ i}
private abbrev V (w : Fin 3 → L) (i : Fin 3) (j : J i) := w j.val / w i
private abbrev M (i : Fin 3) := MvPolynomial (J i) K

private theorem fermatChartRatios_equation (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) :
    1 + (∑ j : J i, V w i j ^ 3) = 0 := by
  let t (j : Fin 3) := (w j / w i) ^ 3
  have hr : ∑ j, t j = 0 := by
    simp only [t, div_pow, div_eq_mul_inv, ← Finset.sum_mul, h, zero_mul]
  have hOne : t i = 1 := by simp [t, div_self hi]
  have he : ∑ j, t j = 1 + ∑ j : J i, t j := by
    rw [← Finset.sum_erase_add Finset.univ t (Finset.mem_univ i), hOne, add_comm]
    exact congrArg (1 + ·) (Finset.sum_subtype (p := fun j => j ≠ i) _ (by simp) t)
  exact he ▸ hr

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Division by a nonzero homogeneous coordinate evaluates the
dehomogenized Fermat chart over any extension field. -/
def fermatFieldChartEvaluation (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) :
    hypersurfaceAffineRing (F := fermatPlaneEquation K) i →ₐ[K] L := by
  let e : M K i →ₐ[K] L := MvPolynomial.aeval (V w i)
  let E := MvPolynomial.aeval (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K)
  have hE : e E = 0 := by
    rw [show E = affineFermatEquation K (J i) from fermatPlaneEquation_dehomogenize K i]
    simpa only [e, affineFermatEquation, map_add, map_one, map_sum, map_pow, MvPolynomial.aeval_X] using
      fermatChartRatios_equation w h i hi
  have hKer : Ideal.span {E} ≤ RingHom.ker e.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr hE
  exact Ideal.Quotient.liftₐ _ e (fun p hp => RingHom.mem_ker.mp (hKer hp))

theorem fermatFieldChartEvaluation_coordinate (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) (j : J i) :
    fermatFieldChartEvaluation K w h i hi (Ideal.Quotient.mk _ (MvPolynomial.X j)) = w j.val / w i := by
  change MvPolynomial.aeval (V w i) (MvPolynomial.X j) = _
  exact MvPolynomial.aeval_X _ _

/-- The field-valued point in the Fermat curve given by a nonzero
homogeneous coordinate and its affine ratios. -/
def fermatFieldChartPoint (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) : Spec (CommRingCat.of L) ⟶ fermatPlaneCurve K :=
  Spec.map (CommRingCat.ofHom (fermatFieldChartEvaluation K w h i hi).toRingHom) ≫
    projectiveHypersurfaceChart (fermatPlaneEquation_homogeneous K) i

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fermatFieldChartPoint_comp_inclusion (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) :
    fermatFieldChartPoint K w h i hi ≫ projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous K) =
      polynomialProjectivePoint K w hi := by
  unfold fermatFieldChartPoint
  rw [Category.assoc, projectiveHypersurfaceChart_comp_inclusion, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, polynomialProjectivePoint_eq_coordinateInclusion K w hi i hi]
  rfl

/-- If two homogeneous coordinates are nonzero, their evaluated affine
charts represent exactly the same point of the actual projective curve. -/
theorem fermatFieldChartPoint_independent (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) (j : Fin 3) (hj : w j ≠ 0) :
    fermatFieldChartPoint K w h i hi = fermatFieldChartPoint K w h j hj := by
  let f := projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous K)
  apply (cancel_mono f).mp
  rw [fermatFieldChartPoint_comp_inclusion, fermatFieldChartPoint_comp_inclusion]
  rfl

end

end Uniruledness.AbelianCover
