import Uniruledness.AppendixA.WallTransitions
import Uniruledness.AppendixA.ToricOpens

/-!
# The overlap of the two geometric wall charts

The two affine-line charts of the reduced wall curve agree on the
Laurent-polynomial spectrum, using inverse coordinates.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

private noncomputable def wallAffineIso (w : WallIndex) (e : Fin 2) :
    wallCurveChart R w e ≅ Spec (CommRingCat.of (Polynomial R)) :=
  (wallCurveChart_affineLine R w e).choose

private theorem wallAffineIso_fst (w : WallIndex) (e : Fin 2) :
    pullback.fst (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w) =
      (wallAffineIso R w e).hom ≫ wallChartMap R w e :=
  (wallCurveChart_affineLine R w e).choose_spec

/-- The affine-line parametrization of one of the two geometric wall charts. -/
noncomputable def wallAffineChart (w : WallIndex) (e : Fin 2) :
    Spec (CommRingCat.of (Polynomial R)) ⟶ wallCurve R w :=
  (wallAffineIso R w e).inv ≫ wallCurveChartInclusion R w e

theorem wallAffineChart_isOpenImmersion (w : WallIndex) (e : Fin 2) :
    IsOpenImmersion (wallAffineChart R w e) := by
  let _ := wallCurveChartInclusion_isOpenImmersion R w e
  unfold wallAffineChart
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem wallAffineChart_comp (w : WallIndex) (e : Fin 2) :
    wallAffineChart R w e ≫ wallCurveInclusion R w =
      wallChartMap R w e ≫ maximalChartInclusion R (wallChart w e) := by
  let f := maximalChartInclusion R (wallChart w e)
  let g := wallCurveInclusion R w
  let c := wallAffineIso R w e
  change (c.inv ≫ pullback.snd f g) ≫ g = wallChartMap R w e ≫ f
  rw [Category.assoc, ← pullback.condition, wallAffineIso_fst, Category.assoc, Iso.inv_hom_id_assoc]

theorem wallAffineCharts_jointlySurjective (w : WallIndex) (x : wallCurve R w) :
    ∃ (e : Fin 2) (y : Spec (CommRingCat.of (Polynomial R))), wallAffineChart R w e y = x := by
  obtain ⟨e, z, hz⟩ := wallCurveCharts_jointlySurjective R w x
  refine ⟨e, (wallAffineIso R w e).hom z, ?_⟩
  change wallCurveChartInclusion R w e ((wallAffineIso R w e).inv ((wallAffineIso R w e).hom z)) = x
  rw [Iso.hom_inv_id_apply, hz]

omit [IsDomain R] in
/-- The left coordinate of the overlap is the Laurent-polynomial parameter. -/
noncomputable def wallLaurentLeft :
    Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom Polynomial.toLaurentAlg.toRingHom)

omit [IsDomain R] in
/-- The right coordinate of the overlap is the inverse parameter. -/
noncomputable def wallLaurentRight :
    Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg).toRingHom)

omit [IsDomain R] in
theorem wallLaurentLeft_isOpenImmersion : IsOpenImmersion (wallLaurentLeft R) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (LaurentPolynomial R))))
  exact IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial R)

omit [IsDomain R] in
theorem wallLaurentLeft_range :
    Set.range ⇑(wallLaurentLeft R) =
      (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) : Set (PrimeSpectrum (Polynomial R))) := by
  change Set.range (PrimeSpectrum.comap (algebraMap (Polynomial R) (LaurentPolynomial R))) = _
  exact PrimeSpectrum.localization_away_comap_range (LaurentPolynomial R) (Polynomial.X : Polynomial R)

private noncomputable def wallLaurentToFace (w : WallIndex) :
    Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ faceScheme R (wallRays w) :=
  Spec.map (CommRingCat.ofHom (wallOverlapEvaluation R w).toRingHom)

private theorem wallLaurentToFace_left (w : WallIndex) :
    wallLaurentToFace R w ≫ faceMap R (wallRays_subset_chart w 0) =
      wallLaurentLeft R ≫ wallChartMap R w 0 := by
  unfold wallLaurentToFace wallLaurentLeft wallChartMap faceMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a : ChartRing R (chartFacets (wallChart w 0)) →ₐ[R] LaurentPolynomial R =>
    Spec.map (CommRingCat.ofHom a.toRingHom)) (wallOverlapEvaluation_left R w)

private theorem wallLaurentToFace_right (w : WallIndex) :
    wallLaurentToFace R w ≫ faceMap R (wallRays_subset_chart w 1) =
      wallLaurentRight R ≫ wallChartMap R w 1 := by
  unfold wallLaurentToFace wallLaurentRight wallChartMap faceMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a : ChartRing R (chartFacets (wallChart w 1)) →ₐ[R] LaurentPolynomial R =>
    Spec.map (CommRingCat.ofHom a.toRingHom))
    (by simpa only [AlgHom.comp_assoc] using wallOverlapEvaluation_right R w)

set_option backward.isDefEq.respectTransparency false in
/-- The two geometric wall charts are glued using inverse coordinates. -/
theorem wallLaurent_comp_eq (w : WallIndex) :
    wallLaurentLeft R ≫ wallAffineChart R w 0 = wallLaurentRight R ≫ wallAffineChart R w 1 := by
  let g := wallCurveInclusion R w
  let _ : IsClosedImmersion g := wallCurveInclusion_isClosedImmersion R w
  apply (cancel_mono g).mp
  simp only [Category.assoc, wallAffineChart_comp]
  rw [← Category.assoc, ← wallLaurentToFace_left, Category.assoc]
  rw [← Category.assoc (wallLaurentRight R), ← wallLaurentToFace_right, Category.assoc]
  let s : FanFace := ⟨wallRays w, wallChart w 0, wallRays_subset_chart w 0⟩
  rw [faceMap_comp_maximalChartInclusion R s (wallChart w 0) (wallRays_subset_chart w 0),
    faceMap_comp_maximalChartInclusion R s (wallChart w 1) (wallRays_subset_chart w 1)]

set_option backward.isDefEq.respectTransparency false in
/-- The overlap of the two affine-line charts of the reduced geometric wall curve. -/
noncomputable def wallLaurentPullbackIso (w : WallIndex) :
    Spec (CommRingCat.of (LaurentPolynomial R)) ≅ pullback (wallAffineChart R w 0) (wallAffineChart R w 1) := by
  let f := wallAffineChart R w 0
  let g := wallAffineChart R w 1
  let p : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ pullback f g :=
    pullback.lift (wallLaurentLeft R) (wallLaurentRight R) (wallLaurent_comp_eq R w)
  let _ : IsOpenImmersion g := wallAffineChart_isOpenImmersion R w 1
  have hp : p ≫ pullback.fst f g = wallLaurentLeft R := pullback.lift_fst _ _ _
  let _ : IsOpenImmersion (p ≫ pullback.fst f g) := hp.symm ▸ wallLaurentLeft_isOpenImmersion R
  let _ : IsOpenImmersion p := IsOpenImmersion.of_comp p (pullback.fst f g)
  let _ : IsIso p := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top p
    apply TopologicalSpace.Opens.ext
    change Set.range p = Set.univ
    apply Set.eq_univ_of_forall
    intro x
    let y := pullback.fst f g x
    let z := pullback.snd f g x
    let c := wallAffineIso R w 0
    have hxy : f y = g z :=
      congrArg (fun a : pullback f g ⟶ wallCurve R w => a x) pullback.condition
    have hy : wallCurveChartInclusion R w 0 (c.inv y) ∈ Set.range (wallCurveChartInclusion R w 1) := by
      refine ⟨(wallAffineIso R w 1).inv z, ?_⟩
      exact hxy.symm
    have hy' := (wallCurveChart_affineLine_overlap R w (e := 0) (e' := 1) (by decide)
      c (wallAffineIso_fst R w 0) (c.inv y)).mp hy
    rw [Iso.inv_hom_id_apply] at hy'
    have hm : y ∈ Set.range ⇑(wallLaurentLeft R) := (wallLaurentLeft_range R).symm ▸ hy'
    obtain ⟨q, hq⟩ := hm
    refine ⟨q, (pullback.fst f g).isOpenEmbedding.injective ?_⟩
    change (p ≫ pullback.fst f g) q = y
    rwa [hp]
  exact asIso p

end Uniruledness.AppendixA
