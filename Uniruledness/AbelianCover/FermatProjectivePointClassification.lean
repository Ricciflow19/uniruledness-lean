import Mathlib.Topology.Algebra.Projectivization
import Uniruledness.AbelianCover.FermatProjectiveFieldCharts
import Uniruledness.AppendixA.ProjectiveFieldPointsCoordinates

/-!
# Complex points of the projective Fermat curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators LinearAlgebra.Projectivization

noncomputable section

variable (K : Type) [Field K] [CharZero K]

private abbrev A (i : Fin 3) := hypersurfaceAffineRing (F := fermatPlaneEquation K) i
private abbrev c (i : Fin 3) := projectiveHypersurfaceChart (fermatPlaneEquation_homogeneous K) i
private abbrev p := fermatPlaneCurveMap K
private abbrev S := Spec (CommRingCat.of K)

private def normalizedCoordinates (i : Fin 3) (e : A K i →ₐ[K] K) (j : Fin 3) : K :=
  e (Ideal.Quotient.mk _ (projectiveCoordinateAffineValue K i j))

private theorem normalizedCoordinates_one (i : Fin 3) (e : A K i →ₐ[K] K) :
    normalizedCoordinates K i e i = 1 := by
  rw [normalizedCoordinates, projectiveCoordinateAffineValue, dif_pos rfl, map_one, map_one]

private theorem normalizedCoordinates_equation (i : Fin 3) (e : A K i →ₐ[K] K) :
    (∑ j, normalizedCoordinates K i e j ^ 3) = 0 := by
  let q : MvPolynomial {j : Fin 3 // j ≠ i} K →ₐ[K] K := e.comp (Ideal.Quotient.mkₐ K _)
  have h : q (MvPolynomial.aeval (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K)) = 0 := by
    change e (Ideal.Quotient.mk _ _) = _
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  change (∑ j, q (projectiveCoordinateAffineValue K i j) ^ 3) = 0
  simpa only [fermatPlaneEquation, map_sum, map_pow, MvPolynomial.aeval_X] using h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every ground-field point of the actual projective Fermat
hypersurface has coordinates on the ordinary Fermat equation. -/
theorem exists_fermatFieldChartPoint_eq (x : S K ⟶ fermatPlaneCurve K) (hx : x ≫ p K = 𝟙 _) :
    ∃ (w : Fin 3 → K) (h : (∑ j, w j ^ 3) = 0) (i : Fin 3) (hi : w i ≠ 0),
      w i = 1 ∧ fermatFieldChartPoint K w h i hi = x := by
  let s := IsLocalRing.closedPoint K
  obtain ⟨i, y, hy⟩ := (projectiveHypersurfaceOpenCover (fermatPlaneEquation_homogeneous K)).exists_eq (x s)
  change Fin 3 at i
  let j := c K i
  have hR : Set.range x ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    have ht : t = s := Subsingleton.elim _ _
    exact ⟨y, hy.trans (congrArg x ht).symm⟩
  let l := IsOpenImmersion.lift j x hR
  have hl : l ≫ j = x := IsOpenImmersion.lift_fac _ _ _
  have hL : l ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A K i))) =
      Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [← projectiveHypersurfaceChart_comp_structureMap (fermatPlaneEquation_homogeneous K) i,
      ← Category.assoc, hl, hx]
    simp
  let E := affineExtensionFieldPointEquiv K K (A K i)
  let e := E ⟨l, hL⟩
  let w := normalizedCoordinates K i e
  let hi : w i = 1 := normalizedCoordinates_one K i e
  let hOne : w i ≠ 0 := hi.symm ▸ one_ne_zero
  let h := normalizedCoordinates_equation K i e
  refine ⟨w, h, i, hOne, hi, ?_⟩
  have hEval : fermatFieldChartEvaluation K w h i hOne = e := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    change fermatFieldChartEvaluation K w h i hOne (Ideal.Quotient.mk _ (MvPolynomial.X k)) =
      e (Ideal.Quotient.mk _ (MvPolynomial.X k))
    rw [fermatFieldChartEvaluation_coordinate, hi, div_one]
    simp [w, normalizedCoordinates, projectiveCoordinateAffineValue, k.property]
  unfold fermatFieldChartPoint
  rw [hEval]
  calc
    _ = (E.symm e).val ≫ j := by rw [affineExtensionFieldPointEquiv_symm_val]
    _ = l ≫ j := by rw [Equiv.symm_apply_apply]
    _ = x := hl

private theorem fermatFieldChartPoint_ground (w : Fin 3 → K) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) : fermatFieldChartPoint K w h i hi ≫ p K = 𝟙 _ := by
  change fermatFieldChartPoint K w h i hi ≫
    (projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous K) ≫
      polynomialProjectiveStructureMap (Fin 3) K) = _
  rw [← Category.assoc, fermatFieldChartPoint_comp_inclusion, polynomialProjectivePoint_comp_structureMap]
  simp

private theorem nonzero_coordinate {I : Type} (w : I → K) (hw : w ≠ 0) :
    ∃ i, w i ≠ 0 := by
  by_contra! h
  exact hw (funext h)

private theorem fermatEquation_scalar {v w : Fin 3 → K} (a : K) (he : ∀ i, w i = a * v i)
    (h : (∑ j, v j ^ 3) = 0) : (∑ j, w j ^ 3) = 0 := by
  simp_rw [he, mul_pow, ← Finset.mul_sum, h, mul_zero]

/-- The homogeneous Fermat equation inside the ordinary projectivization. -/
def fermatProjectiveSolutions :=
  {q : ℙ K (Fin 3 → K) // (∑ i, q.rep i ^ 3) = 0}

private def solutionPoint (q : fermatProjectiveSolutions K) :
    {x : S K ⟶ fermatPlaneCurve K // x ≫ p K = 𝟙 _} := by
  let w := q.val.rep
  let h : (∑ j, w j ^ 3) = 0 := q.property
  let i := Classical.choose (nonzero_coordinate K w q.val.rep_ne_zero)
  let hi := Classical.choose_spec (nonzero_coordinate K w q.val.rep_ne_zero)
  exact ⟨fermatFieldChartPoint K w h i hi, fermatFieldChartPoint_ground K w h i hi⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The field-valued scheme points of the Fermat cubic are exactly the
points in projective space satisfying the ordinary homogeneous equation. -/
def fermatProjectiveSolutionsEquiv :
    fermatProjectiveSolutions K ≃ {x : S K ⟶ fermatPlaneCurve K // x ≫ p K = 𝟙 _} :=
  Equiv.ofBijective (solutionPoint K) ⟨by
    intro a b h
    have H := congrArg (fun t : S K ⟶ fermatPlaneCurve K =>
      t ≫ projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous K)) (congrArg Subtype.val h)
    change (fermatFieldChartPoint K a.val.rep a.property _ _) ≫ _ =
      (fermatFieldChartPoint K b.val.rep b.property _ _) ≫ _ at H
    rw [fermatFieldChartPoint_comp_inclusion, fermatFieldChartPoint_comp_inclusion] at H
    obtain ⟨r, _, hr⟩ := (polynomialProjectivePoint_eq_iff_scalar K _ _ _ _).mp H
    apply Subtype.ext
    rw [← Projectivization.mk_rep a.val, ← Projectivization.mk_rep b.val]
    exact ((Projectivization.mk_eq_mk_iff' K b.val.rep a.val.rep b.val.rep_ne_zero a.val.rep_ne_zero).mpr
      ⟨r, (funext hr).symm⟩).symm, by
    intro x
    obtain ⟨w, hw, i, hi, _, hx⟩ := exists_fermatFieldChartPoint_eq K x.val x.property
    have h0 : w ≠ 0 := by intro h; exact hi (congrFun h i)
    let q := Projectivization.mk K w h0
    have hEq : Projectivization.mk K q.rep q.rep_ne_zero = Projectivization.mk K w h0 :=
      Projectivization.mk_rep q
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K q.rep w q.rep_ne_zero h0).mp hEq
    have hu' (j : Fin 3) : q.rep j = (u : K) * w j := (congrFun hu j).symm
    have hQ := fermatEquation_scalar K (u : K) hu' hw
    refine ⟨⟨q, hQ⟩, Subtype.ext ?_⟩
    rw [← hx]
    apply (cancel_mono (projectiveHypersurfaceInclusion (fermatPlaneEquation_homogeneous K))).mp
    change fermatFieldChartPoint K q.rep hQ _ _ ≫ _ = fermatFieldChartPoint K w hw i hi ≫ _
    rw [fermatFieldChartPoint_comp_inclusion, fermatFieldChartPoint_comp_inclusion]
    exact (polynomialProjectivePoint_eq_iff_scalar K _ _ _ _).mpr
      ⟨↑u⁻¹, Units.ne_zero _, fun j => by rw [hu' j, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]⟩⟩

end

end Uniruledness.AbelianCover
