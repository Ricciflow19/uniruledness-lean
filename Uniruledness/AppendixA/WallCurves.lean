import Mathlib.Algebra.MvPolynomial.Equiv
import Uniruledness.AppendixA.BoundaryDivisors
import Uniruledness.AppendixA.WallCharts

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable (R : Type u) [CommRing R]

/-- The closed set common to the two ray boundaries of a wall. -/
noncomputable def wallCurveSupport (w : WallIndex) : Closeds (toricScheme R) :=
  ⟨{x | ∀ a ∈ wallRays w, x ∈ rayBoundarySet R a}, by
    have h : {x : toricScheme R | ∀ a ∈ wallRays w, x ∈ rayBoundarySet R a} =
        ⋂ a : ↥(wallRays w), rayBoundarySet R a.val := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
    rw [h]
    exact isClosed_iInter (fun a => rayBoundarySet_isClosed R a.val)⟩

/-- The wall curve with the reduced induced structure on the intersection. -/
noncomputable def wallCurve (w : WallIndex) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal (wallCurveSupport R w)).subscheme

noncomputable def wallCurveInclusion (w : WallIndex) : wallCurve R w ⟶ toricScheme R :=
  (Scheme.IdealSheafData.vanishingIdeal (wallCurveSupport R w)).subschemeι

theorem wallCurveInclusion_isClosedImmersion (w : WallIndex) : IsClosedImmersion (wallCurveInclusion R w) :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (wallCurveSupport R w)).subschemeι)

theorem wallCurveInclusion_range (w : WallIndex) :
    Set.range (wallCurveInclusion R w) = (wallCurveSupport R w : Set (toricScheme R)) :=
  Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal (wallCurveSupport R w))

theorem wallCurve_isReduced (w : WallIndex) : AlgebraicGeometry.IsReduced (wallCurve R w) :=
  vanishingSubscheme_isReduced (wallCurveSupport R w)

/-- The restriction of the curve to its `e`-th adjacent affine chart. -/
noncomputable def wallCurveChart (w : WallIndex) (e : Fin 2) : Scheme.{u} :=
  pullback (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w)

noncomputable def wallCurveChartInclusion (w : WallIndex) (e : Fin 2) : wallCurveChart R w e ⟶ wallCurve R w :=
  pullback.snd (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w)

theorem wallCurveChartInclusion_isOpenImmersion (w : WallIndex) (e : Fin 2) :
    IsOpenImmersion (wallCurveChartInclusion R w e) := by
  let f := maximalChartInclusion R (wallChart w e)
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R (wallChart w e)
  exact inferInstanceAs (IsOpenImmersion (pullback.snd f (wallCurveInclusion R w)))

private theorem chart_contains_wall_of_mem (w : WallIndex) (i : MaximalChart)
    (x : faceScheme R (chartFacets i)) (hx : maximalChartInclusion R i x ∈ wallCurveSupport R w) :
    wallRays w ⊆ chartFacets i := by
  intro a ha
  by_contra h
  have hmem : maximalChartInclusion R i x ∈ rayBoundarySet R a := hx a ha
  have hz := (maximalChartInclusion_mem_rayBoundarySet_iff R a i x).mp hmem
  rw [chartRayZero_eq_empty_of_notMem R (Finset.Subset.rfl : chartFacets i ⊆ _) h] at hz
  exact hz

theorem wallCurveCharts_jointlySurjective (w : WallIndex) (y : wallCurve R w) :
    ∃ (e : Fin 2) (x : wallCurveChart R w e), wallCurveChartInclusion R w e x = y := by
  obtain ⟨i, x, hx⟩ := maximalCharts_jointlySurjective R (wallCurveInclusion R w y)
  have hy : wallCurveInclusion R w y ∈ (wallCurveSupport R w : Set (toricScheme R)) := by
    rw [← wallCurveInclusion_range R w]
    exact ⟨y, rfl⟩
  have hi := chart_contains_wall_of_mem R w i x (by rwa [hx])
  obtain ⟨e, he⟩ : ∃ e : Fin 2, i = wallChart w e := by
    rcases (wallChart_iff w i).mp hi with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  subst i
  have hmem : y ∈ Set.range (pullback.snd (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w)) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hmem
  exact ⟨e, z, hz⟩

private noncomputable def axisEvaluation (k : Fin 3) : MvPolynomial (Fin 3) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun j => if j = k then Polynomial.X else 0

private theorem axisEvaluation_surjective (k : Fin 3) : Function.Surjective (axisEvaluation R k) := by
  intro p
  refine ⟨Polynomial.toMvPolynomial k p, ?_⟩
  simp [axisEvaluation, MvPolynomial.aeval_toMvPolynomial]

private theorem axisEvaluation_ker (k : Fin 3) :
    RingHom.ker (axisEvaluation R k).toRingHom = Ideal.span (MvPolynomial.X '' {j | j ≠ k}) := by
  classical
  let b : Set (Fin 3) := {j | j ≠ k}
  let ρ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
    MvPolynomial.aeval fun j => if j ∈ bᶜ then MvPolynomial.X j else 0
  have hρ : (Polynomial.toMvPolynomial k).comp (axisEvaluation R k) = ρ := by
    ext j
    by_cases h : j = k
    · subst j
      simp [ρ, b, axisEvaluation, Polynomial.toMvPolynomial_X]
    · simp [ρ, b, axisEvaluation, h]
  change _ = Ideal.span (MvPolynomial.X '' b)
  rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
  change RingHom.ker (axisEvaluation R k).toRingHom = RingHom.ker ρ.toRingHom
  rw [← hρ]
  ext p
  simp only [RingHom.mem_ker]
  change (axisEvaluation R k) p = 0 ↔ Polynomial.toMvPolynomial k (axisEvaluation R k p) = 0
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact (Polynomial.toMvPolynomial_injective k)
      (h.trans (map_zero (Polynomial.toMvPolynomial (R := R) k)).symm)

/-- The polynomial coordinate on the wall chart comes from the third ray. -/
noncomputable def wallChartEvaluation (w : WallIndex) (e : Fin 2) :
    ChartRing R (chartFacets (wallChart w e)) →ₐ[R] Polynomial R :=
  (axisEvaluation R (wallAxis w e)).comp (maximalChartRingEquiv R (wallChart w e)).toAlgHom

theorem wallChartEvaluation_surjective (w : WallIndex) (e : Fin 2) :
    Function.Surjective (wallChartEvaluation R w e) :=
  (axisEvaluation_surjective R (wallAxis w e)).comp (maximalChartRingEquiv R (wallChart w e)).surjective

/-- In the ambient affine chart the wall curve is cut out by the two boundary equations. -/
theorem wallChartEvaluation_ker (w : WallIndex) (e : Fin 2) :
    RingHom.ker (wallChartEvaluation R w e).toRingHom =
      Ideal.span (rayEquation R (Finset.Subset.rfl : chartFacets (wallChart w e) ⊆ _) ''
        (wallRays w : Set (Fin 6))) := by
  let i := wallChart w e
  let f := (maximalChartRingEquiv R i).toRingHom
  let a := rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _)
  let I := Ideal.span (a '' (wallRays w : Set (Fin 6)))
  have hmap : I.map f = Ideal.span (MvPolynomial.X '' {j | j ≠ wallAxis w e}) := by
    rw [Ideal.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have hbi : b ∈ chartFacets i := wallRays_subset_chart w e hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbi
      exact ⟨j, (wallAxis_iff w e j).mp hb, (maximalChartRingEquiv_rayEquation R i j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨a (chartFacet i j), ⟨chartFacet i j, (wallAxis_iff w e j).mpr hj, rfl⟩,
        maximalChartRingEquiv_rayEquation R i j⟩
  change (RingHom.ker (axisEvaluation R (wallAxis w e)).toRingHom).comap f = I
  rw [axisEvaluation_ker, ← hmap,
    Ideal.comap_map_of_bijective f (show Function.Bijective f from (maximalChartRingEquiv R i).bijective)]

noncomputable def wallChartMap (w : WallIndex) (e : Fin 2) :
    Spec (CommRingCat.of (Polynomial R)) ⟶ faceScheme R (chartFacets (wallChart w e)) :=
  Spec.map (CommRingCat.ofHom (wallChartEvaluation R w e).toRingHom)

/-- Each of the two wall charts is an affine line, with its explicit immersion into the ambient chart. -/
theorem wallCurveChart_affineLine [IsDomain R] (w : WallIndex) (e : Fin 2) :
    ∃ c : wallCurveChart R w e ≅ Spec (CommRingCat.of (Polynomial R)),
      pullback.fst (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w) =
        c.hom ≫ wallChartMap R w e := by
  let i := wallChart w e
  let S := CommRingCat.of (ChartRing R (chartFacets i))
  let f : Spec S ⟶ toricScheme R := maximalChartInclusion R i
  let g := wallCurveInclusion R w
  let p := wallChartEvaluation R w e
  let I : Ideal S := RingHom.ker p.toRingHom
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R i
  let _ : AlgebraicGeometry.IsReduced (wallCurve R w) := wallCurve_isReduced R w
  have hI : I.IsRadical := (RingHom.ker_isRadical_iff_reduced_of_surjective
      (f := p.toRingHom) (wallChartEvaluation_surjective R w e)).mpr inferInstance
  have hs : (⇑f) ⁻¹' Set.range (⇑g) = PrimeSpectrum.zeroLocus (I : Set S) := by
    have hk : I = Ideal.span (rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) ''
        (wallRays w : Set (Fin 6))) := wallChartEvaluation_ker R w e
    rw [hk, PrimeSpectrum.zeroLocus_span]
    change maximalChartInclusion R i ⁻¹' Set.range (wallCurveInclusion R w) = _
    rw [wallCurveInclusion_range R w]
    ext x
    change (∀ a ∈ wallRays w, maximalChartInclusion R i x ∈ rayBoundarySet R a) ↔ _
    rw [PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro hx _ hz
      obtain ⟨a, ha, rfl⟩ := hz
      have hm := (maximalChartInclusion_mem_rayBoundarySet_iff R a i x).mp (hx a ha)
      exact (PrimeSpectrum.mem_zeroLocus x _).mp hm (Set.mem_singleton _)
    · intro hx a ha
      apply (maximalChartInclusion_mem_rayBoundarySet_iff R a i x).mpr
      exact (PrimeSpectrum.mem_zeroLocus x _).mpr
        (Set.singleton_subset_iff.mpr (hx ⟨a, ha, rfl⟩))
  obtain ⟨c, hc⟩ := reducedClosedPullback_specQuotient f g (wallCurveInclusion_isClosedImmersion R w) I hI hs
  let d := Ideal.quotientKerAlgEquivOfSurjective (wallChartEvaluation_surjective R w e)
  let dS := Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op
  have hd : wallChartMap R w e = dS.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    have hcomp : d.toRingHom.comp (Ideal.Quotient.mk I) = p.toRingHom := by
      ext x
      exact Ideal.quotientKerAlgEquivOfSurjective_mk (wallChartEvaluation_surjective R w e) x
    change Spec.map (CommRingCat.ofHom p.toRingHom) =
      Spec.map (CommRingCat.ofHom d.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
  refine ⟨c ≪≫ dS.symm, ?_⟩
  change pullback.fst f g = (c.hom ≫ dS.inv) ≫ wallChartMap R w e
  rw [hc, hd, Category.assoc, dS.inv_hom_id_assoc]

end Uniruledness.AppendixA
