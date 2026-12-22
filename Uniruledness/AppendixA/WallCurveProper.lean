import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Uniruledness.AppendixA.ToricSeparated
import Uniruledness.AppendixA.ToricSmooth
import Uniruledness.AppendixA.WallCurveComparison

/-!
# Properness and integrality of the geometric wall curves

A map from a field can be written on one affine chart. Over the
fraction field of a valuation ring, either its coordinate or its
inverse extends to the valuation ring. The Laurent chart is dense
and integral, so the reduced wall curve is integral as well.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory LaurentPolynomial

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The structure morphism of the reduced wall curve. -/
noncomputable def wallStructureMap (w : WallIndex) : wallCurve R w ⟶ Spec (CommRingCat.of R) :=
  wallCurveInclusion R w ≫ toricStructureMap R

theorem wallStructureMap_separated (w : WallIndex) : IsSeparated (wallStructureMap R w) := by
  letI := wallCurveInclusion_isClosedImmersion R w
  letI := toricStructureMap_separated R
  unfold wallStructureMap
  infer_instance

theorem wallStructureMap_locallyOfFiniteType (w : WallIndex) :
    LocallyOfFiniteType (wallStructureMap R w) := by
  letI := wallCurveInclusion_isClosedImmersion R w
  letI := toricStructureMap_locallyOfFinitePresentation R
  unfold wallStructureMap
  infer_instance

theorem wallCurve_compactSpace (w : WallIndex) : CompactSpace (wallCurve R w) := by
  let C := wallAffineCover R w
  letI : Finite C.I₀ := inferInstanceAs (Finite (Fin 2))
  letI (e : C.I₀) : CompactSpace (C.X e) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (Polynomial R)))
  exact C.compactSpace

set_option backward.isDefEq.respectTransparency.types false in
theorem wallStructureMap_quasiCompact (w : WallIndex) : QuasiCompact (wallStructureMap R w) :=
  (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)
    (f := wallStructureMap R w)).mpr (wallCurve_compactSpace R w)

omit [IsDomain R] in
private theorem wallLaurentProjection_denseRange (e : Fin 2) :
    DenseRange (wallLaurentProjection R e) := by
  fin_cases e
  · change DenseRange (PrimeSpectrum.comap (Polynomial.toLaurent (R := R)))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot (Polynomial.toLaurent (R := R))).mp Polynomial.toLaurent_injective]
    exact bot_le
  · let g := (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := R))).toRingHom
    change DenseRange (PrimeSpectrum.comap g)
    have hg : Function.Injective g := LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hg]
    exact bot_le

/-- The common Laurent chart is dense in the geometric wall curve. -/
theorem wallLaurentCurveMap_denseRange (w : WallIndex) : DenseRange (wallLaurentCurveMap R w) := by
  intro x
  obtain ⟨e, y, rfl⟩ := wallAffineCharts_jointlySurjective R w x
  have hy := wallLaurentProjection_denseRange R e y
  have h := image_closure_subset_closure_image (wallAffineChart R w e).continuous
    (s := Set.range (wallLaurentProjection R e))
    (show wallAffineChart R w e y ∈
      (wallAffineChart R w e) '' closure (Set.range (wallLaurentProjection R e)) from ⟨y, hy, rfl⟩)
  rw [← Set.range_comp] at h
  change wallAffineChart R w e y ∈ closure
    (Set.range (wallLaurentProjection R e ≫ wallAffineChart R w e)) at h
  rw [wallLaurentProjection_comp_affineChart] at h
  exact h

/-- The reduced wall curve is integral. -/
theorem wallCurve_isIntegral (w : WallIndex) : IsIntegral (wallCurve R w) := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨?_, wallCurve_isReduced R w⟩
  let _ : IsDomain (LaurentPolynomial R) :=
    IsLocalization.Away.isDomain (LaurentPolynomial R)
      (show (Polynomial.X : Polynomial R) ≠ 0 from Polynomial.X_ne_zero)
  have hi : IsIrreducible (Set.range (wallLaurentCurveMap R w)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of (LaurentPolynomial R)))).image
      (wallLaurentCurveMap R w) (wallLaurentCurveMap R w).continuous.continuousOn
  have hc := hi.closure
  rw [denseRange_iff_closure_range.mp (wallLaurentCurveMap_denseRange R w)] at hc
  exact (irreducibleSpace_def _).mpr hc

private noncomputable def wallCoordinatePoint {S : Type u} [CommRing S]
    (f : R →+* S) (a : S) (w : WallIndex) (e : Fin 2) : Spec (CommRingCat.of S) ⟶ wallCurve R w :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a)) ≫ wallAffineChart R w e

set_option backward.isDefEq.respectTransparency false in
private theorem wallCoordinatePoint_inv_left {F : Type u} [Field F] (f : R →+* F)
    (a : F) (ha : a ≠ 0) (w : WallIndex) :
    wallCoordinatePoint R f a w 0 = wallCoordinatePoint R f a⁻¹ w 1 := by
  let u := Units.mk0 a ha
  let v := CommRingCat.ofHom (LaurentPolynomial.eval₂ f u)
  let L := CommRingCat.ofHom (Polynomial.toLaurentAlg (R := R)).toRingHom
  let H := CommRingCat.ofHom
    (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := R))).toRingHom
  have hL : L ≫ v = CommRingCat.ofHom (Polynomial.eval₂RingHom f a) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      exact LaurentPolynomial.eval₂_toLaurent f u (Polynomial.C c)
    · exact LaurentPolynomial.eval₂_toLaurent f u Polynomial.X
  have hH : H ≫ v = CommRingCat.ofHom (Polynomial.eval₂RingHom f a⁻¹) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change LaurentPolynomial.eval₂ f u (invert (Polynomial.toLaurent (Polynomial.C c))) =
        Polynomial.eval₂ f a⁻¹ (Polynomial.C c)
      rw [Polynomial.toLaurent_C, invert_C, LaurentPolynomial.eval₂_C, Polynomial.eval₂_C]
    · change LaurentPolynomial.eval₂ f u (invert (Polynomial.toLaurent Polynomial.X)) =
        Polynomial.eval₂ f a⁻¹ Polynomial.X
      rw [Polynomial.toLaurent_X, invert_T, LaurentPolynomial.eval₂_T, Polynomial.eval₂_X]
      simp [u]
  change Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a)) ≫ wallAffineChart R w 0 =
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a⁻¹)) ≫ wallAffineChart R w 1
  rw [← hL, ← hH, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  exact congrArg (Spec.map v ≫ ·) (wallLaurent_comp_eq R w)

/-- Evaluation at reciprocal parameters gives the same point on the wall overlap. -/
theorem wallAffineChart_eval_inv {F : Type u} [Field F] [Algebra R F]
    (a : F) (ha : a ≠ 0) (w : WallIndex) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom) ≫ wallAffineChart R w 0 =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval a⁻¹).toRingHom) ≫ wallAffineChart R w 1 :=
  wallCoordinatePoint_inv_left R (algebraMap R F) a ha w

private theorem wallCoordinatePoint_inv {F : Type u} [Field F] (f : R →+* F)
    (a : F) (ha : a ≠ 0) (w : WallIndex) (e : Fin 2) :
    wallCoordinatePoint R f a w e = wallCoordinatePoint R f a⁻¹ w (1 - e) := by
  fin_cases e
  · exact wallCoordinatePoint_inv_left R f a ha w
  · have h : (1 : Fin 2) - 1 = 0 := by decide
    change wallCoordinatePoint R f a w 1 = wallCoordinatePoint R f a⁻¹ w (1 - 1)
    rw [h]
    simpa only [inv_inv] using (wallCoordinatePoint_inv_left R f a⁻¹ (inv_ne_zero ha) w).symm

set_option backward.isDefEq.respectTransparency false in
/-- A point over a valuation field extends by using an integral coordinate. -/
theorem wallStructureMap_valuativeExistence (w : WallIndex) :
    ValuativeCriterion.Existence (wallStructureMap R w) := by
  rintro ⟨A, F, i₁, i₂, h⟩
  let _ (e : Fin 2) : IsOpenImmersion (wallAffineChart R w e) :=
    wallAffineChart_isOpenImmersion R w e
  obtain ⟨e, y, hy⟩ := wallAffineCharts_jointlySurjective R w (i₁ (IsLocalRing.closedPoint F))
  have hrange : Set.range i₁ ⊆ Set.range (wallAffineChart R w e) := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint F)]
    exact ⟨y, hy⟩
  let v := IsOpenImmersion.lift (wallAffineChart R w e) i₁ hrange
  have hv : v ≫ wallAffineChart R w e = i₁ := IsOpenImmersion.lift_fac _ _ _
  let φ := (Spec.preimage i₂).hom
  let m := algebraMap A F
  let a := (Spec.preimage v).hom Polynomial.X
  have hc : CommRingCat.ofHom (algebraMap R (Polynomial R)) ≫ Spec.preimage v =
      Spec.preimage i₂ ≫ CommRingCat.ofHom m := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Spec.map_preimage]
    rw [← wallAffineChart_comp_structureMap, ← Category.assoc, hv]
    exact h.w
  have hEval : Spec.preimage v = CommRingCat.ofHom (Polynomial.eval₂RingHom (m.comp φ) a) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change (Spec.preimage v).hom (Polynomial.C c) = Polynomial.eval₂ (m.comp φ) a (Polynomial.C c)
      rw [Polynomial.eval₂_C]
      exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of F => g c) hc
    · exact (Polynomial.eval₂_X (m.comp φ) a).symm
  have hpoint : wallCoordinatePoint R (m.comp φ) a w e = i₁ := by
    rw [wallCoordinatePoint, ← hEval, Spec.map_preimage, hv]
  have extend (j : Fin 2) (u : A)
      (hu : wallCoordinatePoint R (m.comp φ) (m u) w j = i₁) : h.HasLift := by
    refine ⟨⟨wallCoordinatePoint R φ u w j, ?_, ?_⟩⟩
    · have he : CommRingCat.ofHom (Polynomial.eval₂RingHom φ u) ≫ CommRingCat.ofHom m =
          CommRingCat.ofHom (Polynomial.eval₂RingHom (m.comp φ) (m u)) := by
        apply CommRingCat.hom_ext
        apply Polynomial.ringHom_ext
        · intro c
          change m (Polynomial.eval₂ φ u (Polynomial.C c)) =
            Polynomial.eval₂ (m.comp φ) (m u) (Polynomial.C c)
          simp
        · change m (Polynomial.eval₂ φ u Polynomial.X) =
            Polynomial.eval₂ (m.comp φ) (m u) Polynomial.X
          simp
      change Spec.map (CommRingCat.ofHom m) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ u)) ≫ wallAffineChart R w j = i₁
      rw [← Spec.map_comp_assoc, he]
      exact hu
    · change (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ u)) ≫
        wallAffineChart R w j) ≫ wallCurveInclusion R w ≫ toricStructureMap R = i₂
      rw [Category.assoc, wallAffineChart_comp_structureMap, ← Spec.map_comp, ← Spec.map_preimage i₂]
      congr 1
      apply CommRingCat.hom_ext
      exact Polynomial.eval₂RingHom_comp_C φ u
  by_cases ha : a = 0
  · exact extend e 0 (by simpa only [map_zero, ← ha] using hpoint)
  obtain ⟨u, hu⟩ | ⟨u, hu⟩ :=
    (ValuationRing.iff_isInteger_or_isInteger (K := F) A).mp inferInstance a
  · exact extend e u (by rw [hu]; exact hpoint)
  · exact extend (1 - e) u (by rw [hu, ← wallCoordinatePoint_inv R _ a ha w e, hpoint])

/-- The reduced wall curve is proper over the coefficient scheme. -/
theorem wallStructureMap_proper (w : WallIndex) : IsProper (wallStructureMap R w) := by
  letI := wallStructureMap_quasiCompact R w
  exact
    { toIsSeparated := wallStructureMap_separated R w
      toUniversallyClosed := UniversallyClosed.of_valuativeCriterion _
        (wallStructureMap_valuativeExistence R w)
      toLocallyOfFiniteType := wallStructureMap_locallyOfFiniteType R w }

end Uniruledness.AppendixA
