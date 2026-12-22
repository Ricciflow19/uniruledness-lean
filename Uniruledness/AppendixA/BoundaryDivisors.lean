import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.MvPolynomial.Ideal
import Uniruledness.AppendixA.ToricScheme

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable (R : Type u) [CommRing R]
variable {s t : Finset (Fin 6)} {i j : MaximalChart}

/-- The character of the boundary equation supplied by a containing maximal chart. -/
def rayExponent (hs : s ⊆ chartFacets i) (a : Fin 6) : characterMonoid s :=
  ⟨faceDenominator i ((chartFacets i).erase a), faceDenominator_mem hs _⟩

theorem rayExponent_pairing (hs : s ⊆ chartFacets i) (a : Fin 6) {b : Fin 6} (hb : b ∈ s) :
    rayPairing b (rayExponent hs a) = if b = a then 1 else 0 := by
  change rayPairing b (faceDenominator i ((chartFacets i).erase a)) = _
  rw [faceDenominator_pairing (hs hb)]
  by_cases h : b = a <;> simp [Finset.mem_erase, h, hs hb]

/-- The monomial of weight one on `a` and zero on all other rays of the containing chart. -/
noncomputable def rayEquation (hs : s ⊆ chartFacets i) (a : Fin 6) : ChartRing R s :=
  AddMonoidAlgebra.single (rayExponent hs a) 1

theorem maximalChartRingEquiv_rayEquation (i : MaximalChart) (k : Fin 3) :
    maximalChartRingEquiv R i (rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)) =
      MvPolynomial.X k := by
  rw [rayEquation, maximalChartRingEquiv_single]
  change MvPolynomial.monomial _ (1 : R) = MvPolynomial.monomial (Finsupp.single k 1) 1
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  apply Finsupp.equivFunOnFinite.injective
  rw [Equiv.apply_symm_apply]
  funext l
  have hl : chartFacet i l ∈ chartFacets i := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
  change (rayPairing (chartFacet i l)
    (rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k))).toNat =
      (Finsupp.single k 1) l
  rw [rayExponent_pairing Finset.Subset.rfl _ hl]
  by_cases h : l = k
  · simp [h]
  · have h' : chartFacet i l ≠ chartFacet i k := fun e => h (chartFacet_injective i e)
    simp [h', Ne.symm h]

private theorem monomial_mem_of_pairings_le (I : Ideal (ChartRing R s))
    {m n : characterMonoid s} (hle : ∀ b ∈ s, rayPairing b m ≤ rayPairing b n)
    (hm : AddMonoidAlgebra.single m (1 : R) ∈ I) : AddMonoidAlgebra.single n (1 : R) ∈ I := by
  let d : characterMonoid s := ⟨(n : Character) - (m : Character), by
    intro b hb
    rw [map_sub]
    exact sub_nonneg.mpr (hle b hb)⟩
  have hd : d + m = n := Subtype.ext (sub_add_cancel _ _)
  have hmul : AddMonoidAlgebra.single d (1 : R) * AddMonoidAlgebra.single m (1 : R) =
      AddMonoidAlgebra.single n (1 : R) := by simp [hd]
  rw [← hmul]
  exact I.mul_mem_left _ hm

/-- The equation generates the same ideal whichever containing maximal chart supplies it. -/
theorem rayEquation_mem_iff (I : Ideal (ChartRing R s))
    (hs : s ⊆ chartFacets i) (hs' : s ⊆ chartFacets j) (a : Fin 6) :
    rayEquation R hs a ∈ I ↔ rayEquation R hs' a ∈ I := by
  constructor
  · apply monomial_mem_of_pairings_le R I
    intro b hb
    rw [rayExponent_pairing hs a hb, rayExponent_pairing hs' a hb]
  · apply monomial_mem_of_pairings_le R I
    intro b hb
    rw [rayExponent_pairing hs a hb, rayExponent_pairing hs' a hb]

@[simp] theorem restrictChartRing_rayEquation (ht : t ⊆ s) (hs : s ⊆ chartFacets i) (a : Fin 6) :
    restrictChartRing R ht (rayEquation R hs a) = rayEquation R (ht.trans hs) a := by
  rw [rayEquation, restrictChartRing_single]
  rfl

theorem rayEquation_isUnit_of_notMem (hs : s ⊆ chartFacets i) {a : Fin 6} (ha : a ∉ s) :
    IsUnit (rayEquation R hs a) := by
  let m := rayExponent hs a
  let n : characterMonoid s := ⟨-(m : Character), by
    intro b hb
    have hba : b ≠ a := fun e => ha (e ▸ hb)
    rw [map_neg]
    change 0 ≤ -rayPairing b (rayExponent hs a)
    simp [rayExponent_pairing hs a hb, hba]⟩
  have hn : m + n = 0 := Subtype.ext (add_neg_cancel _)
  have hm : rayEquation R hs a * AddMonoidAlgebra.single n 1 = 1 := by
    change AddMonoidAlgebra.single m (1 : R) * AddMonoidAlgebra.single n 1 = 1
    simp [hn, AddMonoidAlgebra.one_def]
  exact ⟨⟨rayEquation R hs a, AddMonoidAlgebra.single n 1, hm, by simpa [mul_comm] using hm⟩, rfl⟩

/-- A boundary equation on a maximal chart is a nonzerodivisor over a domain. -/
theorem maximalChart_rayEquation_mul_injective [IsDomain R] (i : MaximalChart) (a : Fin 6) :
    Function.Injective (fun f : ChartRing R (chartFacets i) =>
      rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a * f) := by
  let e := maximalChartRingEquiv R i
  let x := rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a
  have hx : e x ≠ 0 := by
    by_cases ha : a ∈ chartFacets i
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      change maximalChartRingEquiv R i (rayEquation R Finset.Subset.rfl (chartFacet i k)) ≠ 0
      rw [maximalChartRingEquiv_rayEquation]
      exact MvPolynomial.X_ne_zero k
    · exact ((rayEquation_isUnit_of_notMem R Finset.Subset.rfl ha).map e.toRingHom).ne_zero
  intro f g h
  apply e.injective
  apply mul_left_cancel₀ hx
  change x * f = x * g at h
  simpa only [map_mul] using congrArg e h

/-- The zero set of the ray equation in a face chart. -/
noncomputable def chartRayZero (hs : s ⊆ chartFacets i) (a : Fin 6) : Set (faceScheme R s) :=
  PrimeSpectrum.zeroLocus {rayEquation R hs a}

theorem chartRayZero_isClosed (hs : s ⊆ chartFacets i) (a : Fin 6) : IsClosed (chartRayZero R hs a) :=
  PrimeSpectrum.isClosed_zeroLocus _

theorem faceMap_mem_chartRayZero_iff (ht : t ⊆ s) (hs : s ⊆ chartFacets i)
    (ht' : t ⊆ chartFacets j) (a : Fin 6) (x : faceScheme R t) :
    faceMap R ht x ∈ chartRayZero R hs a ↔ x ∈ chartRayZero R ht' a := by
  let p : PrimeSpectrum (ChartRing R t) := x
  change PrimeSpectrum.comap (restrictChartRing R ht).toRingHom p ∈
    PrimeSpectrum.zeroLocus {rayEquation R hs a} ↔ p ∈ PrimeSpectrum.zeroLocus {rayEquation R ht' a}
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change restrictChartRing R ht (rayEquation R hs a) ∈ p.asIdeal ↔ rayEquation R ht' a ∈ p.asIdeal
  rw [restrictChartRing_rayEquation]
  exact rayEquation_mem_iff R _ (ht.trans hs) ht' a

theorem chartRayZero_eq_empty_of_notMem (hs : s ⊆ chartFacets i) {a : Fin 6} (ha : a ∉ s) :
    chartRayZero R hs a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let p : PrimeSpectrum (ChartRing R s) := x
  let _ : p.asIdeal.IsPrime := p.isPrime
  change p ∈ PrimeSpectrum.zeroLocus {rayEquation R hs a} at hx
  have he := ((PrimeSpectrum.mem_zeroLocus _ _).mp hx) (Set.mem_singleton (rayEquation R hs a))
  exact p.asIdeal.notMem_of_isUnit (rayEquation_isUnit_of_notMem R hs ha) he

/-- The union of the ray zero sets embedded in the toric scheme. -/
noncomputable def rayBoundarySet (a : Fin 6) : Set (toricScheme R) :=
  ⋃ i : MaximalChart, maximalChartInclusion R i '' chartRayZero R Finset.Subset.rfl a

theorem maximalChartInclusion_mem_rayBoundarySet_iff (a : Fin 6) (i : MaximalChart)
    (x : faceScheme R (chartFacets i)) :
    maximalChartInclusion R i x ∈ rayBoundarySet R a ↔ x ∈ chartRayZero R Finset.Subset.rfl a := by
  constructor
  · intro hx
    obtain ⟨j, y, hy, hyx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hzy, hzx⟩ := (maximalChartInclusion_eq_iff R y x).mp hyx
    have hs : chartFacets j ∩ chartFacets i ⊆ chartFacets j := Finset.inter_subset_left
    have hz := (faceMap_mem_chartRayZero_iff R Finset.inter_subset_left
      (Finset.Subset.rfl : chartFacets j ⊆ _) hs a z).mp (by simpa only [hzy] using hy)
    simpa only [hzx] using (faceMap_mem_chartRayZero_iff R Finset.inter_subset_right
      (Finset.Subset.rfl : chartFacets i ⊆ _) hs a z).mpr hz
  · intro hx
    exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

theorem rayBoundarySet_isClosed (a : Fin 6) : IsClosed (rayBoundarySet R a) := by
  have key : (rayBoundarySet R a)ᶜ = ⋃ i : MaximalChart,
      maximalChartInclusion R i '' (chartRayZero R Finset.Subset.rfl a)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective R x
      exact Set.mem_iUnion.mpr ⟨i, y, fun hy => hx ((maximalChartInclusion_mem_rayBoundarySet_iff R a i y).mpr hy), rfl⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact fun h => hy ((maximalChartInclusion_mem_rayBoundarySet_iff R a i y).mp h)
  apply isOpen_compl_iff.mp
  rw [key]
  apply isOpen_iUnion
  intro i
  let _ := maximalChartInclusion_isOpenImmersion R i
  exact (maximalChartInclusion R i).isOpenEmbedding.isOpenMap _
    (chartRayZero_isClosed R (Finset.Subset.rfl : chartFacets i ⊆ _) a).isOpen_compl

/-- The radical ideal sheaf of the boundary associated to ray `a`. -/
noncomputable def rayBoundaryIdeal (a : Fin 6) : (toricScheme R).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨rayBoundarySet R a, rayBoundarySet_isClosed R a⟩

/-- The boundary with its reduced induced scheme structure. -/
noncomputable def rayBoundary (a : Fin 6) : Scheme.{u} := (rayBoundaryIdeal R a).subscheme

noncomputable def rayBoundaryInclusion (a : Fin 6) : rayBoundary R a ⟶ toricScheme R :=
  (rayBoundaryIdeal R a).subschemeι

theorem rayBoundaryInclusion_isClosedImmersion (a : Fin 6) : IsClosedImmersion (rayBoundaryInclusion R a) :=
  inferInstanceAs (IsClosedImmersion (rayBoundaryIdeal R a).subschemeι)

theorem rayBoundaryInclusion_range (a : Fin 6) :
    Set.range (rayBoundaryInclusion R a : rayBoundary R a → toricScheme R) = rayBoundarySet R a := by
  exact Scheme.IdealSheafData.range_subschemeι (rayBoundaryIdeal R a)

theorem quotient_isReduced_iff {S : Type*} [CommRing S] (I : Ideal S) :
    _root_.IsReduced (S ⧸ I) ↔ I.IsRadical := by
  simpa only [Ideal.mk_ker] using
    (RingHom.ker_isRadical_iff_reduced_of_surjective (Ideal.Quotient.mk_surjective (I := I))).symm

/-- The subscheme of the vanishing ideal of a closed set is reduced. -/
theorem vanishingSubscheme_isReduced {X : Scheme.{u}} (Z : Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let C := I.subschemeCover.openCover
  have _ : ∀ U : C.I₀, AlgebraicGeometry.IsReduced (C.X U) := by
    intro U
    let V : X.affineOpens := U
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, V.1) ⧸ I.ideal V)))
    apply (affine_isReduced_iff _).mpr
    apply (quotient_isReduced_iff _).mpr
    change ((Scheme.IdealSheafData.vanishingIdeal Z).ideal V).IsRadical
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  exact AlgebraicGeometry.IsReduced.of_openCover I.subscheme C

theorem rayBoundary_isReduced (a : Fin 6) : AlgebraicGeometry.IsReduced (rayBoundary R a) :=
  vanishingSubscheme_isReduced _

theorem rayEquation_span_map_coordinates (i : MaximalChart) (k : Fin 3) :
    (Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)}).map
        (maximalChartRingEquiv R i).toRingHom = Ideal.span {MvPolynomial.X k} := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : MvPolynomial (Fin 3) R => Ideal.span {x})
    (maximalChartRingEquiv_rayEquation R i k)

/-- If a chart contains the ray, its boundary equation generates a prime ideal. -/
theorem rayEquation_span_isPrime [IsDomain R] (i : MaximalChart) {a : Fin 6}
    (ha : a ∈ chartFacets i) :
    (Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a}).IsPrime := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  let e := (maximalChartRingEquiv R i).toRingEquiv
  let I := Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)}
  let _ : (I.map e.toRingHom).IsPrime := by
    rw [show I.map e.toRingHom = Ideal.span {MvPolynomial.X k} from rayEquation_span_map_coordinates R i k]
    simpa only [Set.image_singleton] using
      (MvPolynomial.span_X_image_isPrime (R := R) ({k} : Set (Fin 3)))
  have hc : (Ideal.comap e.toRingHom (I.map e.toRingHom)).IsPrime := inferInstance
  rwa [Ideal.comap_map_of_bijective e.toRingHom (show Function.Bijective e.toRingHom from e.bijective)] at hc

private theorem rayEquation_span_isRadical [IsDomain R] (i : MaximalChart) (a : Fin 6) :
    (Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a}).IsRadical := by
  by_cases ha : a ∈ chartFacets i
  · exact (rayEquation_span_isPrime R i ha).isRadical
  · rw [Ideal.span_singleton_eq_top.mpr (rayEquation_isUnit_of_notMem R Finset.Subset.rfl ha)]
    exact le_top

/-- A reduced closed subscheme on an affine open is determined by its zero set. -/
theorem reducedClosedPullback_specQuotient {S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (f : Spec S ⟶ X) [IsOpenImmersion f] (g : Y ⟶ X) [AlgebraicGeometry.IsReduced Y]
    (hg : IsClosedImmersion g) (I : Ideal S) (hI : I.IsRadical)
    (hset : (⇑f) ⁻¹' Set.range (⇑g) = PrimeSpectrum.zeroLocus (I : Set S)) :
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (S ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let _ : AlgebraicGeometry.IsReduced (pullback f g) := isReduced_of_isOpenImmersion (pullback.snd f g)
  have hclosed : IsClosedImmersion (pullback.fst f g) := by
    let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
    let hP : P.IsStableUnderBaseChange := IsClosedImmersion.isStableUnderBaseChange
    exact hP.of_isPullback (IsPullback.of_hasPullback f g).flip hg
  obtain ⟨J, e, he⟩ := (IsClosedImmersion.Spec_iff (f := pullback.fst f g)).mp hclosed
  have hJ : J.IsRadical := (quotient_isReduced_iff _).mp <|
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion e.inv)
  have hquot : Set.range (⇑(pullback.fst f g)) =
      PrimeSpectrum.zeroLocus (J : Set S) := by
    let q : ↑(pullback f g) → PrimeSpectrum (S ⧸ J) := fun y => e.hom y
    have hsurj : Function.Surjective q := fun y => ⟨e.inv y,
      congrArg (fun k : Spec (CommRingCat.of (S ⧸ J)) ⟶ _ => k y) e.inv_hom_id⟩
    calc
      _ = Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J) ∘ q) :=
        congrArg (fun k : pullback f g ⟶ Spec S => Set.range k) he
      _ = _ := by
        rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ,
          range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hIJ : I = J := by
    have hzero := hset.symm.trans ((Scheme.Pullback.range_fst f g).symm.trans hquot)
    have hrad := PrimeSpectrum.zeroLocus_eq_iff.mp hzero
    rwa [hI.radical, hJ.radical] at hrad
  subst J
  exact ⟨e, he⟩

/-- On a maximal chart the boundary inclusion is the quotient by the ray equation. -/
theorem rayBoundary_pullback_chart [IsDomain R] (a : Fin 6) (i : MaximalChart) :
    let f := maximalChartInclusion R i
    let g := rayBoundaryInclusion R a
    let I := Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) a}
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing R (chartFacets i) ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let f : Spec (CommRingCat.of (ChartRing R (chartFacets i))) ⟶ toricScheme R := maximalChartInclusion R i
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R i
  let _ : AlgebraicGeometry.IsReduced (rayBoundary R a) := rayBoundary_isReduced R a
  refine reducedClosedPullback_specQuotient f (rayBoundaryInclusion R a)
    (rayBoundaryInclusion_isClosedImmersion R a) _ (rayEquation_span_isRadical R i a) ?_
  rw [PrimeSpectrum.zeroLocus_span]
  change maximalChartInclusion R i ⁻¹' Set.range (rayBoundaryInclusion R a) = _
  rw [rayBoundaryInclusion_range R a]
  exact Set.ext (maximalChartInclusion_mem_rayBoundarySet_iff R a i)

theorem commonChart_of_boundaryPoint {A : Finset (Fin 6)} (x : toricScheme R)
    (hx : ∀ a ∈ A, x ∈ rayBoundarySet R a) : ∃ i : MaximalChart, A ⊆ chartFacets i := by
  obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective R x
  refine ⟨i, fun a ha => ?_⟩
  by_contra h
  have hy := (maximalChartInclusion_mem_rayBoundarySet_iff R a i y).mp (hx a ha)
  rw [chartRayZero_eq_empty_of_notMem R (Finset.Subset.rfl : chartFacets i ⊆ _) h] at hy
  exact hy

section Incidence

variable [IsDomain R]

private noncomputable def chartOrigin (i : MaximalChart) : faceScheme R (chartFacets i) :=
  PrimeSpectrum.comap (MvPolynomial.constantCoeff.comp (maximalChartRingEquiv R i).toRingHom)
    ⟨⊥, Ideal.isPrime_bot⟩

private theorem chartOrigin_mem_chartRayZero (i : MaximalChart) {a : Fin 6} (ha : a ∈ chartFacets i) :
    chartOrigin R i ∈ chartRayZero R Finset.Subset.rfl a := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  let p : PrimeSpectrum (ChartRing R (chartFacets i)) := chartOrigin R i
  change p ∈ PrimeSpectrum.zeroLocus {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)}
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change MvPolynomial.constantCoeff (maximalChartRingEquiv R i
    (rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k))) ∈ (⊥ : Ideal R)
  simp [maximalChartRingEquiv_rayEquation, MvPolynomial.constantCoeff_X]

/-- The ray boundaries meet precisely when their rays belong to a common cone. -/
theorem rayBoundary_intersection_nonempty_iff (A : Finset (Fin 6)) :
    {x : toricScheme R | ∀ a ∈ A, x ∈ rayBoundarySet R a}.Nonempty ↔
      ∃ i : MaximalChart, A ⊆ chartFacets i := by
  constructor
  · rintro ⟨x, hx⟩
    exact commonChart_of_boundaryPoint R x hx
  · rintro ⟨i, hi⟩
    exact ⟨maximalChartInclusion R i (chartOrigin R i), fun a ha =>
      (maximalChartInclusion_mem_rayBoundarySet_iff R a i _).mpr (chartOrigin_mem_chartRayZero R i (hi ha))⟩

end Incidence

/-- The five minimal nonfaces used in Appendix A give empty boundary intersections. -/
theorem rayBoundary_nonfaces (A : Finset (Fin 6))
    (hA : A ∈ ([{0, 1}, {0, 5}, {1, 2}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 6)))) :
    {x : toricScheme R | ∀ a ∈ A, x ∈ rayBoundarySet R a} = ∅ := by
  have h : ∀ i : MaximalChart, ¬ A ⊆ chartFacets i := by
    have hcheck : ∀ B ∈ ([{0, 1}, {0, 5}, {1, 2}, {2, 3, 4}, {3, 4, 5}] : List (Finset (Fin 6))),
        ∀ i : MaximalChart, ¬ B ⊆ chartFacets i := by decide
    exact hcheck A hA
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi⟩ := commonChart_of_boundaryPoint R x hx
  exact h i hi

end Uniruledness.AppendixA
