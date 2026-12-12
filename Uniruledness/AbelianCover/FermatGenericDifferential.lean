import Uniruledness.AbelianCover.FermatProjectiveChartDifferential
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# The regular chart generators in the function field of the Fermat cubic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable (K : Type) [Field K] [CharZero K]

private abbrev A (i : Fin 3) := hypersurfaceAffineRing (F := fermatPlaneEquation K) i
private abbrev chart (i : Fin 3) := projectiveHypersurfaceChart (fermatPlaneEquation_homogeneous K) i

local instance fermatIntegral : IsIntegral (fermatPlaneCurve K) := fermatPlaneCurve_isIntegral K

local instance fermatChartNonempty (i : Fin 3) : Nonempty (Spec (CommRingCat.of (A K i))) :=
  fermatPlaneChart_nonempty K i

private abbrev F := (fermatPlaneCurve K).functionField

private abbrev q (i : Fin 3) : CommRingCat.of (A K i) ⟶ F K := affineChartFunctionFieldMap (chart K i)

set_option backward.isDefEq.respectTransparency false in
private theorem q_ground (i : Fin 3) :
    CommRingCat.ofHom (algebraMap K (A K i)) ≫ q K i =
      CommRingCat.ofHom (algebraMap K (A K 0)) ≫ q K 0 := by
  apply Spec.map_injective
  have e (j : Fin 3) : Spec.map (CommRingCat.ofHom (algebraMap K (A K j))) =
      chart K j ≫ fermatPlaneCurveMap K := (projectiveHypersurfaceChart_comp_structureMap _ j).symm
  simp only [Spec.map_comp, e, ← Category.assoc, q, affineChartFunctionFieldMap_fromSpec]

/-- The ground-field structure on the actual function field of the Fermat cubic. -/
abbrev fermatFunctionFieldAlgebra : Algebra K (F K) :=
  (CommRingCat.ofHom (algebraMap K (A K 0)) ≫ q K 0).hom.toAlgebra

attribute [local instance] fermatFunctionFieldAlgebra

/-- Evaluation of an actual affine Fermat chart in the common function field. -/
def fermatGenericChartEvaluation (i : Fin 3) : A K i →ₐ[K] F K :=
  { toRingHom := (q K i).hom
    commutes' := fun a => ConcreteCategory.congr_hom (q_ground K i) a }

private def w (j : Fin 3) : F K :=
  fermatGenericChartEvaluation K 0 (Ideal.Quotient.mk _ (projectiveCoordinateAffineValue K 0 j))

private theorem w_eq_one : w K 0 = 1 := by
  rw [w, projectiveCoordinateAffineValue, dif_pos rfl, map_one, map_one]

private theorem w_ne_zero (j : Fin 3) : w K j ≠ 0 := by
  by_cases h : j = 0
  · subst j
    simp [w_eq_one]
  · unfold w
    rw [projectiveCoordinateAffineValue, dif_neg h]
    intro hz
    have hInjective : Function.Injective (fermatGenericChartEvaluation K 0) :=
      affineChartFunctionFieldMap_injective (chart K 0)
    apply fermatPlaneChart_coordinate_ne_zero K 0 ⟨j, h⟩
    apply hInjective
    rwa [map_zero]

private theorem w_equation : (∑ j, w K j ^ 3) = 0 := by
  let v : MvPolynomial {j : Fin 3 // j ≠ 0} K →ₐ[K] F K :=
    (fermatGenericChartEvaluation K 0).comp (Ideal.Quotient.mkₐ K _)
  have h : v (MvPolynomial.aeval (projectiveCoordinateAffineValue K 0) (fermatPlaneEquation K)) = 0 := by
    change fermatGenericChartEvaluation K 0 (Ideal.Quotient.mk _ _) = _
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  change (∑ j, v (projectiveCoordinateAffineValue K 0 j) ^ 3) = 0
  simpa only [fermatPlaneEquation, map_sum, map_pow, MvPolynomial.aeval_X] using h

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_zero :
    fermatFieldChartEvaluation K (w K) (w_equation K) 0 (w_ne_zero K 0) =
      fermatGenericChartEvaluation K 0 := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change fermatFieldChartEvaluation K (w K) (w_equation K) 0 (w_ne_zero K 0)
    (Ideal.Quotient.mk _ (MvPolynomial.X j)) = fermatGenericChartEvaluation K 0 (Ideal.Quotient.mk _ (MvPolynomial.X j))
  rw [fermatFieldChartEvaluation_coordinate, w_eq_one, div_one]
  simp only [w, projectiveCoordinateAffineValue, dif_neg j.property]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_eq (i : Fin 3) :
    fermatFieldChartEvaluation K (w K) (w_equation K) i (w_ne_zero K i) =
      fermatGenericChartEvaluation K i := by
  let e := fermatFieldChartEvaluation K (w K) (w_equation K) i (w_ne_zero K i)
  have hPoint : fermatFieldChartPoint K (w K) (w_equation K) i (w_ne_zero K i) =
      (fermatPlaneCurve K).fromSpecStalk (genericPoint (fermatPlaneCurve K)) := by
    calc
      _ = fermatFieldChartPoint K (w K) (w_equation K) 0 (w_ne_zero K 0) :=
        fermatFieldChartPoint_independent K (w K) (w_equation K) i (w_ne_zero K i) 0 (w_ne_zero K 0)
      _ = _ := by
        unfold fermatFieldChartPoint
        rw [evaluation_zero]
        exact affineChartFunctionFieldMap_fromSpec (chart K 0)
  have h : CommRingCat.ofHom e.toRingHom = q K i := by
    apply Spec.map_injective
    apply (cancel_mono (chart K i)).mp
    exact hPoint.trans (affineChartFunctionFieldMap_fromSpec (chart K i)).symm
  exact AlgHom.ext (fun a => ConcreteCategory.congr_hom h a)

set_option maxHeartbeats 4400000 in
/-- All regular generators agree as rational differentials on the actual curve. -/
theorem fermatProjectiveChartDifferential_sameGeneric (i j : Fin 3) :
    cotangentOfAlgHom (fermatGenericChartEvaluation K i) (fermatProjectiveChartDifferential K i) =
      cotangentOfAlgHom (fermatGenericChartEvaluation K j) (fermatProjectiveChartDifferential K j) := by
  rw [← evaluation_eq K i, ← evaluation_eq K j,
    fermatProjectiveChartDifferential_toField, fermatProjectiveChartDifferential_toField]
  exact fermatCyclicFieldDifferential_independent (w K) (w_equation K) i j (w_ne_zero K i) (w_ne_zero K j)

end

end Uniruledness.AbelianCover
