import Mathlib.AlgebraicGeometry.Limits
import Uniruledness.AppendixA.WallCurves

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

private noncomputable def specIdeal {S : CommRingCat.{u}} (I : (Spec S).IdealSheafData) : Ideal S :=
  (I.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso S).inv.hom

private theorem specIdeal_eq_map {S : CommRingCat.{u}} (I : (Spec S).IdealSheafData) :
    specIdeal I = (I.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso S).hom.hom :=
  Ideal.comap_symm (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv

private theorem specIdeal_iSup {S : CommRingCat.{u}} {ι : Type*} (I : ι → (Spec S).IdealSheafData) :
    specIdeal (⨆ i, I i) = ⨆ i, specIdeal (I i) := by
  simp only [specIdeal_eq_map, Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.map_iSup]

private theorem specIdeal_ker_SpecMap {S T : CommRingCat.{u}} (f : S ⟶ T) :
    specIdeal (Spec.map f).ker = RingHom.ker f.hom := by
  have htop : (Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top _⟩ = RingHom.ker (Spec.map f).appTop.hom := by
    rw [Scheme.ker_of_isAffine]
    simp
  rw [specIdeal, htop, RingHom.comap_ker, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.hom_comp]
  exact RingHom.ker_equiv_comp f.hom (Scheme.ΓSpecIso T).commRingCatIsoToRingEquiv.symm

private theorem specIdeal_ker_quotient {S : CommRingCat.{u}} (I : Ideal S) :
    specIdeal (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker = I := by
  rw [specIdeal_ker_SpecMap]
  change RingHom.ker (Ideal.Quotient.mk I) = I
  rw [Ideal.mk_ker]

private theorem specClosedQuotient {S : CommRingCat.{u}} {Y : Scheme.{u}} (g : Y ⟶ Spec S)
    (hg : IsClosedImmersion g) :
    ∃ e : Y ≅ Spec (CommRingCat.of (S ⧸ specIdeal g.ker)),
      g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (specIdeal g.ker))) := by
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp hg
  have h : specIdeal g.ker = J := by
    rw [he, Scheme.Hom.ker_comp_of_isIso, specIdeal_ker_quotient]
  subst J
  exact ⟨e, he⟩

variable (R : Type u) [CommRing R]

/-- The ideal of the scheme-theoretic intersection of the indicated boundary divisors. -/
noncomputable def boundaryIntersectionIdeal (A : Finset (Fin 6)) : (toricScheme R).IdealSheafData :=
  ⨆ a : ↥A, rayBoundaryIdeal R a.val

noncomputable def boundaryIntersection (A : Finset (Fin 6)) : Scheme.{u} :=
  (boundaryIntersectionIdeal R A).subscheme

noncomputable def boundaryIntersectionInclusion (A : Finset (Fin 6)) : boundaryIntersection R A ⟶ toricScheme R :=
  (boundaryIntersectionIdeal R A).subschemeι

theorem boundaryIntersectionInclusion_isClosedImmersion (A : Finset (Fin 6)) :
    IsClosedImmersion (boundaryIntersectionInclusion R A) :=
  inferInstanceAs (IsClosedImmersion (boundaryIntersectionIdeal R A).subschemeι)

/-- A morphism whose kernel contains each boundary ideal has a unique lift to the intersection. -/
theorem boundaryIntersection_lift {Y : Scheme.{u}} (A : Finset (Fin 6)) (g : Y ⟶ toricScheme R)
    (h : ∀ a ∈ A, rayBoundaryIdeal R a ≤ g.ker) :
    ∃! f : Y ⟶ boundaryIntersection R A, f ≫ boundaryIntersectionInclusion R A = g := by
  let j := boundaryIntersectionInclusion R A
  let _ : IsClosedImmersion j := boundaryIntersectionInclusion_isClosedImmersion R A
  have hj : j.ker ≤ g.ker := by
    change (boundaryIntersectionIdeal R A).subschemeι.ker ≤ g.ker
    rw [Scheme.IdealSheafData.ker_subschemeι, boundaryIntersectionIdeal]
    exact iSup_le fun a => h a.val a.property
  refine ⟨IsClosedImmersion.lift j g hj, IsClosedImmersion.lift_fac j g hj, ?_⟩
  intro f hf
  exact (cancel_mono j).mp (hf.trans (IsClosedImmersion.lift_fac j g hj).symm)

theorem boundaryIntersectionInclusion_range (A : Finset (Fin 6)) :
    Set.range (boundaryIntersectionInclusion R A) = {x | ∀ a ∈ A, x ∈ rayBoundarySet R a} := by
  change Set.range (boundaryIntersectionIdeal R A).subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι, boundaryIntersectionIdeal, Scheme.IdealSheafData.support_iSup]
  ext x
  simp [rayBoundaryIdeal, Subtype.forall]

/-- The equations of a scheme-theoretic boundary intersection in a maximal chart. -/
noncomputable def boundaryChartIdeal (A : Finset (Fin 6)) (i : MaximalChart) : Ideal (ChartRing R (chartFacets i)) :=
  Ideal.span (rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) '' (A : Set (Fin 6)))

theorem boundaryChartIdeal_map (A : Finset (Fin 6)) (i : MaximalChart) (hA : A ⊆ chartFacets i) :
    (boundaryChartIdeal R A i).map (maximalChartRingEquiv R i).toRingHom =
      Ideal.span (MvPolynomial.X '' (chartFacet i ⁻¹' (A : Set (Fin 6)))) := by
  let f := (maximalChartRingEquiv R i).toRingHom
  let a := rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _)
  change (Ideal.span (a '' (A : Set (Fin 6)))).map f = _
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hA hb)
    exact ⟨k, hb, (maximalChartRingEquiv_rayEquation R i k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨a (chartFacet i k), ⟨chartFacet i k, hk, rfl⟩, maximalChartRingEquiv_rayEquation R i k⟩

theorem boundaryChartIdeal_eq_top_of_not_subset (A : Finset (Fin 6)) (i : MaximalChart)
    (hA : ¬ A ⊆ chartFacets i) : boundaryChartIdeal R A i = ⊤ := by
  obtain ⟨a, ha, hai⟩ := Finset.not_subset.mp hA
  have h : Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a} ≤ boundaryChartIdeal R A i :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨a, ha, rfl⟩)
  rw [Ideal.span_singleton_eq_top.mpr (rayEquation_isUnit_of_notMem R Finset.Subset.rfl hai)] at h
  exact top_le_iff.mp h

theorem boundaryChartIdeal_isRadical [IsDomain R] (A : Finset (Fin 6)) (i : MaximalChart) :
    (boundaryChartIdeal R A i).IsRadical := by
  by_cases hA : A ⊆ chartFacets i
  · let e := (maximalChartRingEquiv R i).toRingEquiv
    have h : ((boundaryChartIdeal R A i).map e.toRingHom).IsRadical := by
      rw [boundaryChartIdeal_map R A i hA]
      exact (MvPolynomial.span_X_image_isPrime _).isRadical
    have hc := h.comap (f := e.toRingHom)
    rwa [Ideal.comap_map_of_bijective e.toRingHom (show Function.Bijective e.toRingHom from e.bijective)] at hc
  · rw [boundaryChartIdeal_eq_top_of_not_subset R A i hA]
    exact le_top

private theorem rayBoundary_localSpecIdeal [IsDomain R] (i : MaximalChart) (a : Fin 6) :
    specIdeal ((rayBoundaryIdeal R a).comap
        (maximalChartInclusion R i : Spec (CommRingCat.of (ChartRing R (chartFacets i))) ⟶ toricScheme R)) =
      Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a} := by
  obtain ⟨e, he⟩ := rayBoundary_pullback_chart R a i
  let S := CommRingCat.of (ChartRing R (chartFacets i))
  let f : Spec S ⟶ toricScheme R := maximalChartInclusion R i
  let g := rayBoundaryInclusion R a
  let J : Ideal S := Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a}
  let q : Spec (CommRingCat.of (S ⧸ J)) ⟶ Spec S := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have he' : pullback.fst f g = e.hom ≫ q := he
  have hker : (e.hom ≫ q).ker = q.ker := Scheme.Hom.ker_comp_of_isIso e.hom q
  change specIdeal (pullback.fst f g).ker = J
  exact (congrArg (fun p : pullback f g ⟶ Spec S => specIdeal p.ker) he').trans
    ((congrArg specIdeal hker).trans (specIdeal_ker_quotient J))

private theorem boundaryIntersection_localSpecIdeal [IsDomain R] (A : Finset (Fin 6)) (i : MaximalChart) :
    specIdeal ((boundaryIntersectionIdeal R A).comap
        (maximalChartInclusion R i : Spec (CommRingCat.of (ChartRing R (chartFacets i))) ⟶ toricScheme R)) =
      boundaryChartIdeal R A i := by
  let f : Spec (CommRingCat.of (ChartRing R (chartFacets i))) ⟶ toricScheme R := maximalChartInclusion R i
  change specIdeal ((⨆ a : ↥A, rayBoundaryIdeal R a.val).comap f) = _
  rw [(Scheme.IdealSheafData.map_gc (f := f)).l_iSup, specIdeal_iSup]
  have hfun : (fun a : ↥A => specIdeal ((rayBoundaryIdeal R a.val).comap f)) =
      (fun a : ↥A => Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a.val}) :=
    funext fun a => rayBoundary_localSpecIdeal R i a.val
  rw [hfun]
  refine le_antisymm (iSup_le fun a => Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
  · exact Set.singleton_subset_iff.mpr ⟨a.val, a.property, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (le_iSup (fun b : ↥A => Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) b.val})
      ⟨a, ha⟩) (Ideal.subset_span (Set.mem_singleton _))

/-- The scheme-theoretic intersection restricts to the quotient by all its chart equations. -/
theorem boundaryIntersection_pullback_chart [IsDomain R] (A : Finset (Fin 6)) (i : MaximalChart) :
    let f := maximalChartInclusion R i
    let g := boundaryIntersectionInclusion R A
    let I := boundaryChartIdeal R A i
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing R (chartFacets i) ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let f : Spec (CommRingCat.of (ChartRing R (chartFacets i))) ⟶ toricScheme R := maximalChartInclusion R i
  let g := boundaryIntersectionInclusion R A
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  let hP : P.IsStableUnderBaseChange := IsClosedImmersion.isStableUnderBaseChange
  have hclosed : IsClosedImmersion (pullback.fst f g) :=
    hP.of_isPullback (IsPullback.of_hasPullback f g).flip (boundaryIntersectionInclusion_isClosedImmersion R A)
  have h : specIdeal (pullback.fst f g).ker = boundaryChartIdeal R A i :=
    boundaryIntersection_localSpecIdeal R A i
  change ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing R (chartFacets i) ⧸ boundaryChartIdeal R A i)),
    pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (boundaryChartIdeal R A i)))
  rw [← h]
  exact specClosedQuotient (pullback.fst f g) hclosed

private noncomputable def boundaryIntersectionCover (A : Finset (Fin 6)) : (boundaryIntersection R A).OpenCover where
  I₀ := MaximalChart
  X i := pullback (maximalChartInclusion R i) (boundaryIntersectionInclusion R A)
  f i := pullback.snd (maximalChartInclusion R i) (boundaryIntersectionInclusion R A)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      obtain ⟨i, y, hy⟩ := maximalCharts_jointlySurjective R (boundaryIntersectionInclusion R A x)
      refine ⟨i, ?_⟩
      have hx : x ∈ Set.range (pullback.snd (maximalChartInclusion R i) (boundaryIntersectionInclusion R A)) := by
        rw [Scheme.Pullback.range_snd]
        exact ⟨y, hy⟩
      exact hx
    · intro i
      let f := maximalChartInclusion R i
      let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R i
      exact inferInstanceAs (IsOpenImmersion (pullback.snd f (boundaryIntersectionInclusion R A)))

/-- The scheme-theoretic boundary intersections over a domain are reduced. -/
theorem boundaryIntersection_isReduced [IsDomain R] (A : Finset (Fin 6)) :
    AlgebraicGeometry.IsReduced (boundaryIntersection R A) := by
  let C := boundaryIntersectionCover R A
  have _ : ∀ i : C.I₀, AlgebraicGeometry.IsReduced (C.X i) := by
    intro i
    obtain ⟨e, _⟩ := boundaryIntersection_pullback_chart R A i
    have hred : _root_.IsReduced (ChartRing R (chartFacets i) ⧸ boundaryChartIdeal R A i) :=
      (quotient_isReduced_iff _).mpr (boundaryChartIdeal_isRadical R A i)
    exact @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso (g := e.hom))
      ((affine_isReduced_iff _).mpr hred)
  exact AlgebraicGeometry.IsReduced.of_openCover (boundaryIntersection R A) C

theorem boundaryIntersectionIdeal_radical [IsDomain R] (A : Finset (Fin 6)) :
    (boundaryIntersectionIdeal R A).radical = boundaryIntersectionIdeal R A := by
  let I := boundaryIntersectionIdeal R A
  let _ : AlgebraicGeometry.IsReduced I.subscheme := boundaryIntersection_isReduced R A
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal]
  apply Ideal.IsRadical.radical
  apply (quotient_isReduced_iff _).mp
  let e := I.subschemeObjIso U
  exact isReduced_of_injective e.inv.hom e.commRingCatIsoToRingEquiv.symm.injective

/-- Any set of rays contained in no cone gives the empty scheme-theoretic intersection. -/
theorem boundaryIntersection_not_face_initial (A : Finset (Fin 6))
    (hA : ¬ ∃ i : MaximalChart, A ⊆ chartFacets i) : Nonempty (IsInitial (boundaryIntersection R A)) := by
  let _ : IsEmpty (boundaryIntersection R A) := ⟨fun x => by
    let y := boundaryIntersectionInclusion R A x
    have hy : y ∈ Set.range (boundaryIntersectionInclusion R A) := ⟨x, rfl⟩
    rw [boundaryIntersectionInclusion_range] at hy
    exact hA (commonChart_of_boundaryPoint R y hy)⟩
  exact ⟨isInitialOfIsEmpty⟩

/-- The known minimal nonfaces have empty scheme-theoretic intersection. -/
theorem boundaryIntersection_nonfaces_initial (A : Finset (Fin 6))
    (hA : A ∈ ([{0, 1}, {0, 5}, {1, 2}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 6)))) :
    Nonempty (IsInitial (boundaryIntersection R A)) := by
  have hr := (boundaryIntersectionInclusion_range R A).trans (rayBoundary_nonfaces R A hA)
  let _ : IsEmpty (boundaryIntersection R A) := ⟨fun x => (Set.eq_empty_iff_forall_notMem.mp hr)
    (boundaryIntersectionInclusion R A x) ⟨x, rfl⟩⟩
  exact ⟨isInitialOfIsEmpty⟩

/-- The wall curve is the scheme-theoretic intersection of its two boundary divisors. -/
theorem wallCurve_eq_boundaryIntersection [IsDomain R] (w : WallIndex) :
    wallCurve R w = boundaryIntersection R (wallRays w) := by
  let A := wallRays w
  let I := boundaryIntersectionIdeal R A
  have h : I.support = wallCurveSupport R w := by
    apply TopologicalSpace.Closeds.ext
    exact (Scheme.IdealSheafData.range_subschemeι I).symm.trans (boundaryIntersectionInclusion_range R A)
  have hI := Scheme.IdealSheafData.vanishingIdeal_support (I := I)
  rw [h, boundaryIntersectionIdeal_radical R A] at hI
  exact congrArg Scheme.IdealSheafData.subscheme hI

end Uniruledness.AppendixA
