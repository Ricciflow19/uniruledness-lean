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
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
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

theorem wallChartEvaluation_rayEquation (w : WallIndex) (e : Fin 2) (k : Fin 3) :
    wallChartEvaluation R w e (rayEquation R (Finset.Subset.rfl : chartFacets (wallChart w e) ⊆ _)
      (chartFacet (wallChart w e) k)) = if k = wallAxis w e then Polynomial.X else 0 := by
  simp [wallChartEvaluation, maximalChartRingEquiv_rayEquation, axisEvaluation]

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
    let x' : PrimeSpectrum S := x
    change (∀ a ∈ wallRays w, maximalChartInclusion R i x ∈ rayBoundarySet R a) ↔
      x' ∈ PrimeSpectrum.zeroLocus (rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) ''
        (wallRays w : Set (Fin 6)))
    rw [PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro hx _ hz
      obtain ⟨a, ha, rfl⟩ := hz
      have hm := (maximalChartInclusion_mem_rayBoundarySet_iff R a i x).mp (hx a ha)
      exact (PrimeSpectrum.mem_zeroLocus x' _).mp hm (Set.mem_singleton _)
    · intro hx a ha
      apply (maximalChartInclusion_mem_rayBoundarySet_iff R a i x).mpr
      exact (PrimeSpectrum.mem_zeroLocus x' _).mpr
        (Set.singleton_subset_iff.mpr (hx ⟨a, ha, rfl⟩))
  obtain ⟨c, hc⟩ := reducedClosedPullback_specQuotient f g (wallCurveInclusion_isClosedImmersion R w) I hI hs
  let d : (ChartRing R (chartFacets i) ⧸ I) ≃ₐ[R] Polynomial R :=
    Ideal.quotientKerAlgEquivOfSurjective (wallChartEvaluation_surjective R w e)
  let dS : Spec (CommRingCat.of (Polynomial R)) ≅ Spec (CommRingCat.of (S ⧸ I)) :=
    Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op
  have hd : wallChartMap R w e = dS.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    have hcomp : d.toRingHom.comp (Ideal.Quotient.mk I) = p.toRingHom := by
      apply RingHom.ext
      intro x
      exact Ideal.quotientKerAlgEquivOfSurjective_mk (wallChartEvaluation_surjective R w e) x
    exact (congrArg (fun k : S →+* Polynomial R => Spec.map (CommRingCat.ofHom k)) hcomp.symm).trans
      ((congrArg Spec.map (CommRingCat.ofHom_comp _ _)).trans (Spec.map_comp _ _))
  refine ⟨c ≪≫ dS.symm, ?_⟩
  let q : Spec (CommRingCat.of (S ⧸ I)) ⟶ Spec S := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let l : Spec (CommRingCat.of (Polynomial R)) ⟶ Spec S := wallChartMap R w e
  have hd' : l = dS.hom ≫ q := hd
  change pullback.fst f g = (c.hom ≫ dS.inv) ≫ l
  have hcomp : (c.hom ≫ dS.inv) ≫ (dS.hom ≫ q) = c.hom ≫ q := by
    rw [Category.assoc, dS.inv_hom_id_assoc]
  exact hc.trans (hcomp.symm.trans
    (congrArg (fun k : Spec (CommRingCat.of (Polynomial R)) ⟶ Spec S => (c.hom ≫ dS.inv) ≫ k) hd'.symm))

/-- The equation defining the principal open where the wall charts overlap. -/
noncomputable def wallAxisEquation (w : WallIndex) (e : Fin 2) : ChartRing R (chartFacets (wallChart w e)) :=
  faceMonomial R Finset.Subset.rfl (wallRays w)

theorem wallChartEvaluation_axisEquation (w : WallIndex) (e : Fin 2) :
    wallChartEvaluation R w e (wallAxisEquation R w e) = Polynomial.X := by
  let i := wallChart w e
  have h : wallAxisEquation R w e = rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _)
      (chartFacet i (wallAxis w e)) := by
    change faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _) (wallRays w) = _
    rw [← wallRays_erase w e]
    rfl
  rw [h]
  change axisEvaluation R (wallAxis w e) (maximalChartRingEquiv R i
      (rayEquation R Finset.Subset.rfl (chartFacet i (wallAxis w e)))) = Polynomial.X
  rw [maximalChartRingEquiv_rayEquation]
  simp [axisEvaluation]

/-- The two surviving coordinates restrict to reciprocal monomials on the common face. -/
theorem wallAxisEquation_overlap_mul (w : WallIndex) :
    restrictChartRing R (wallRays_subset_chart w 0) (wallAxisEquation R w 0) *
      restrictChartRing R (wallRays_subset_chart w 1) (wallAxisEquation R w 1) = 1 := by
  let m (e : Fin 2) : characterMonoid (chartFacets (wallChart w e)) :=
    ⟨faceDenominator (wallChart w e) (wallRays w), faceDenominator_mem Finset.Subset.rfl _⟩
  have hadd : restrictCharacter (wallRays_subset_chart w 0) (m 0) +
      restrictCharacter (wallRays_subset_chart w 1) (m 1) = 0 :=
    Subtype.ext (wallAxisCharacters_add w)
  change restrictChartRing R (wallRays_subset_chart w 0) (AddMonoidAlgebra.single (m 0) 1) *
    restrictChartRing R (wallRays_subset_chart w 1) (AddMonoidAlgebra.single (m 1) 1) = 1
  simp [hadd, AddMonoidAlgebra.one_def]

/-- The wall-relation coefficient is the transition exponent of a wall ray equation.
The exponent is written with natural powers on both sides of the equality. -/
theorem wallRayEquation_transition (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    let h₀ := wallRays_subset_chart w 0
    let h₁ := wallRays_subset_chart w 1
    let z := restrictChartRing R h₀ (wallAxisEquation R w 0)
    let n := (indexedWallRelation w).coefficient a
    rayEquation R h₀ a * z ^ (-n).toNat = rayEquation R h₁ a * z ^ n.toNat := by
  let h₀ := wallRays_subset_chart w 0
  let h₁ := wallRays_subset_chart w 1
  let n := (indexedWallRelation w).coefficient a
  let m (e : Fin 2) : characterMonoid (wallRays w) :=
    ⟨faceDenominator (wallChart w e) ((chartFacets (wallChart w e)).erase a),
      faceDenominator_mem (wallRays_subset_chart w e) _⟩
  let d : characterMonoid (wallRays w) :=
    ⟨faceDenominator (wallChart w 0) (wallRays w), faceDenominator_mem h₀ _⟩
  have hzd : restrictChartRing R h₀ (wallAxisEquation R w 0) = AddMonoidAlgebra.single d 1 := by
    change restrictChartRing R h₀ (AddMonoidAlgebra.single
      (⟨faceDenominator (wallChart w 0) (wallRays w), faceDenominator_mem Finset.Subset.rfl _⟩ :
        characterMonoid (chartFacets (wallChart w 0))) 1) = _
    rw [restrictChartRing_single]
    rfl
  have hchar : m 0 + (-n).toNat • d = m 1 + n.toNat • d := by
    apply Subtype.ext
    change (m 0 : Character) + (-n).toNat • (d : Character) = (m 1 : Character) + n.toNat • (d : Character)
    have hm : (m 0 : Character) = (m 1 : Character) + n • (d : Character) :=
      wallRayEquation_transition_character w a ha
    rw [hm]
    have hn : n + ((-n).toNat : ℤ) = (n.toNat : ℤ) := by omega
    funext k
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    rw [← hn, add_mul]
    simp only [Int.cast_id]
    ring
  change AddMonoidAlgebra.single (m 0) (1 : R) * (restrictChartRing R h₀ (wallAxisEquation R w 0)) ^ (-n).toNat =
    AddMonoidAlgebra.single (m 1) 1 * (restrictChartRing R h₀ (wallAxisEquation R w 0)) ^ n.toNat
  rw [hzd]
  simp [hchar]

private theorem maximalChart_preimage_range (i j : MaximalChart) :
    (⇑(maximalChartInclusion R i)) ⁻¹' Set.range (maximalChartInclusion R j) =
      (PrimeSpectrum.basicOpen (faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _)
        (chartFacets i ∩ chartFacets j)) : Set (PrimeSpectrum (ChartRing R (chartFacets i)))) := by
  have h := faceMap_range R (Finset.Subset.rfl : chartFacets i ⊆ _)
    (Finset.inter_subset_left : chartFacets i ∩ chartFacets j ⊆ chartFacets i)
  rw [← h]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hx, _⟩ := (maximalChartInclusion_eq_iff R x y).mp hy.symm
    exact ⟨z, hx⟩
  · rintro ⟨z, hx⟩
    refine ⟨faceMap R Finset.inter_subset_right z, ?_⟩
    exact ((maximalChartInclusion_eq_iff R x _).mpr ⟨z, hx, rfl⟩).symm

theorem wallCurveChart_mem_overlap_iff (w : WallIndex) {e e' : Fin 2} (h : e ≠ e')
    (z : wallCurveChart R w e) :
    wallCurveChartInclusion R w e z ∈ Set.range (wallCurveChartInclusion R w e') ↔
      (pullback.fst (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w) z :
        PrimeSpectrum (ChartRing R (chartFacets (wallChart w e)))) ∈
        PrimeSpectrum.basicOpen (wallAxisEquation R w e) := by
  let f := maximalChartInclusion R (wallChart w e)
  let f' := maximalChartInclusion R (wallChart w e')
  let g := wallCurveInclusion R w
  have hc : f (pullback.fst f g z) = g (pullback.snd f g z) :=
    congrArg (fun k : wallCurveChart R w e ⟶ toricScheme R => k z) pullback.condition
  change pullback.snd f g z ∈ Set.range (pullback.snd f' g) ↔ _
  rw [Scheme.Pullback.range_snd]
  change g (pullback.snd f g z) ∈ Set.range f' ↔ _
  rw [← hc]
  change pullback.fst f g z ∈ (⇑f) ⁻¹' Set.range f' ↔ _
  rw [maximalChart_preimage_range, wallCharts_inter_of_ne w h]
  rfl

/-- Under the affine-line presentation, the overlap is the principal open of the variable. -/
theorem wallCurveChart_affineLine_overlap (w : WallIndex) {e e' : Fin 2} (h : e ≠ e')
    (c : wallCurveChart R w e ≅ Spec (CommRingCat.of (Polynomial R)))
    (hc : pullback.fst (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w) =
      c.hom ≫ wallChartMap R w e) (z : wallCurveChart R w e) :
    wallCurveChartInclusion R w e z ∈ Set.range (wallCurveChartInclusion R w e') ↔
      (c.hom z : PrimeSpectrum (Polynomial R)) ∈ PrimeSpectrum.basicOpen Polynomial.X := by
  rw [wallCurveChart_mem_overlap_iff R w h]
  let x : PrimeSpectrum (Polynomial R) := c.hom z
  have hz : (pullback.fst (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w) z :
        PrimeSpectrum (ChartRing R (chartFacets (wallChart w e)))) =
      PrimeSpectrum.comap (wallChartEvaluation R w e).toRingHom x :=
    congrArg (fun k : wallCurveChart R w e ⟶ faceScheme R (chartFacets (wallChart w e)) =>
      (k z : PrimeSpectrum (ChartRing R (chartFacets (wallChart w e))))) hc
  change (pullback.fst (maximalChartInclusion R (wallChart w e)) (wallCurveInclusion R w) z :
    PrimeSpectrum (ChartRing R (chartFacets (wallChart w e)))) ∈ _ ↔ x ∈ _
  rw [hz]
  change wallChartEvaluation R w e (wallAxisEquation R w e) ∉ x.asIdeal ↔
    (Polynomial.X : Polynomial R) ∉ x.asIdeal
  rw [wallChartEvaluation_axisEquation]

end Uniruledness.AppendixA
