import Uniruledness.AbelianCover.AffineFieldPoints
import Uniruledness.AbelianCover.BranchLocalCoordinates
import Uniruledness.AbelianCover.BranchPointLocalization
import Uniruledness.AbelianCover.ExplicitBranchTransversality
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AbelianCover.NormalizationSpecChart
import Uniruledness.AppendixA.AffineSheafLocalization

/-!
# Smoothness of the normalization defined by the four explicit sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA KaehlerDifferential TopologicalSpace

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

theorem hBranchPolynomialSections_span_eq_top (i : MaximalChart) :
    Ideal.span (Set.range (hBranchPolynomialSection K i)) = ⊤ := by
  have h := congrArg (Ideal.map (maximalChartRingEquiv K i).toRingHom) (hBranchSection_span_eq_top (K := K) i)
  change Ideal.span (Set.range ((maximalChartRingEquiv K i).toRingHom ∘
    fun b : Fin 4 => (hBranchSection K b).onChart i)) = ⊤
  simpa only [Ideal.map_span, Ideal.map_top, ← Set.range_comp] using h

theorem hBranchPolynomialSections_differentials {F : Type u} [Field F] [CharZero F]
    (f : MvPolynomial (Fin 3) K →+* F) (i : MaximalChart) :
    LinearIndependent F (fun b : {b : Fin 4 // f (hBranchPolynomialSection K i b) = 0} =>
      branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) (hBranchPolynomialSection K i b.val)) := by
  classical
  let B : Finset (Fin 4) := Finset.univ.filter (fun b => f (hBranchPolynomialSection K i b) = 0)
  have hb (j : Fin 4) : j ∈ B ↔ f (hBranchPolynomialSection K i j) = 0 := by simp [B]
  let E : {b : Fin 4 // f (hBranchPolynomialSection K i b) = 0} ≃ (B : Set (Fin 4)) :=
    { toFun := fun j => ⟨j.val, (hb j.val).mpr j.property⟩
      invFun := fun j => ⟨j.val, (hb j.val).mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := hBranchSection_point_differentials_independent f i B (fun j hj => (hb j).mp hj)
  exact (linearIndependent_equiv E).mpr h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A transverse affine neighbourhood in one of the original toric
charts, including the section and differential data used by the cubic model. -/
structure ExplicitBranchTransverseChart (i : MaximalChart) where
  ring : CommRingCat.{u}
  ground : Algebra K ring
  chart : Spec ring ⟶ toricScheme K
  chartOpenImmersion : IsOpenImmersion chart
  sourceNonempty : Nonempty (Spec ring)
  overGround : letI := ground
    chart ≫ toricStructureMap K = Spec.map (CommRingCat.ofHom (algebraMap K ring))
  polyRestriction : CommRingCat.of (MvPolynomial (Fin 3) K) ⟶ ring
  polyRestriction_comp : Spec.map polyRestriction ≫ hBranchPolynomialChart K i = chart
  branchSections : Fin 4 → ring
  branchSections_eq : branchSections = polyRestriction.hom ∘ hBranchPolynomialSection K i
  genericFiber : letI := chartOpenImmersion
    letI := sourceNonempty
    BranchAlgebra ((affineChartFunctionFieldMap chart).hom ∘ branchSections) ≃ₐ[(toricScheme K).functionField]
      KummerField (hBranchRatio K)
  perm : Equiv.Perm (Fin 4)
  denominator : ringˣ
  denominator_eq : branchSections (perm 3) = (denominator : ring)
  coordinates : Fin 3 → ring
  active : Finset (Fin 3)
  coordinate_eq : ∀ j ∈ active, coordinates j = branchLocalRatio (branchSections ∘ perm) denominator j
  unit_off_active : ∀ j ∉ active, IsUnit (branchLocalRatio (branchSections ∘ perm) denominator j)
  three_isUnit : IsUnit (3 : ring)
  etaleCoordinates : letI := ground
    Etale (cubeChartCoordinateMap K ring coordinates)
  cotangentFrame : letI := ground
    Module.Basis (Fin 3) ring Ω[ring⁄K]
  cotangentFrame_eq : letI := ground
    ∀ j, cotangentFrame j = D K ring (polyRestriction.hom (MvPolynomial.X j))

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the original chart has a transverse neighbourhood
with the actual localized branch equations and a base cotangent frame. -/
theorem hBranchNormalization_transverse_neighbourhood (i : MaximalChart)
    (p : Spec (CommRingCat.of (MvPolynomial (Fin 3) K))) {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    ∃ C : ExplicitBranchTransverseChart K i,
      letI := C.chartOpenImmersion
      hBranchPolynomialChart K i p ∈ C.chart ''ᵁ ⊤ := by
  let X := toricScheme K
  let L := KummerField (hBranchRatio K)
  let A := MvPolynomial (Fin 3) K
  let F := affinePointField p
  let f : A →+* F := affinePointFieldMap p
  let s := hBranchPolynomialSection K i
  let b := mvPolynomialBasis K (Fin 3)
  let fₖ := f.comp (algebraMap K A)
  let _ : CharZero F := ⟨fun m n h =>
    Nat.cast_injective (R := K) (fₖ.injective (by simpa only [map_natCast] using h))⟩
  have hInd := hBranchPolynomialSections_differentials K f i
  obtain ⟨c, g, π, v, B, hg, hv, hZero, hUnit, hActive⟩ :=
    branchPoint_exists_unitDenominator f b s (hBranchPolynomialSections_span_eq_top K i) hInd
  let S := Localization.Away c
  let _ : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway c
  let _ : Algebra.Smooth K S := Algebra.Smooth.comp K A S
  let s' := algebraMap A S ∘ s ∘ π
  let b' := branchDifferentialBasis (S := S) b
  let x' := algebraMap A S ∘ (MvPolynomial.X : Fin 3 → A)
  have hb' (j : Fin 3) : b' j = D K S (x' j) :=
    branchDifferentialBasis_apply b MvPolynomial.X (mvPolynomialBasis_apply K (Fin 3)) j
  obtain ⟨r, d, _, hgd, hr, hu, he⟩ :=
    branchRatios_exist_etaleCoordinates K S g 1 (by simp) b' x' hb' s' v B hZero hUnit hActive
  let T := Localization.Away d
  let g' : T →+* F := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hgd)
  have hg' : g'.comp (algebraMap S T) = g := IsLocalization.Away.lift_comp d _
  let π₁ := principalOpenInclusion (CommRingCat.of A) c
  let π₂ := principalOpenInclusion (CommRingCat.of S) d
  let j := hBranchPolynomialChart K i
  let j' := π₂ ≫ π₁ ≫ j
  let q := affineFieldPoint g'
  let _ : Nonempty (Spec (CommRingCat.of T)) := ⟨q⟩
  have hPoint : j' q = j p := by
    change j (π₁ (π₂ q)) = j p
    unfold π₁ π₂ principalOpenInclusion q
    rw [affineFieldPoint_comp, hg', affineFieldPoint_comp, hg, affineFieldPoint_pointFieldMap]
  let φ : CommRingCat.of A ⟶ CommRingCat.of T :=
    CommRingCat.ofHom ((algebraMap S T).comp (algebraMap A S))
  have hφ : Spec.map φ = π₂ ≫ π₁ := by
    rw [← Spec.map_comp]
    rfl
  let _ : IsOpenImmersion (Spec.map φ) := by rw [hφ]; infer_instance
  have hj' : Spec.map φ ≫ j = j' := by rw [hφ, Category.assoc]
  have hMap : j' ≫ toricStructureMap K = Spec.map (CommRingCat.ofHom (algebraMap K T)) := by
    rw [← hj', Category.assoc, hBranchPolynomialChart_comp, ← Spec.map_comp]
    rfl
  let σ := φ.hom ∘ s
  have hField : (affineChartFunctionFieldMap j').hom ∘ σ = hBranchFunctionFieldValue K i := by
    funext b₀
    have h := affineChartFunctionFieldMap_restrict j φ j' hj'
    exact (congrArg (fun z : CommRingCat.of A ⟶ X.functionField => z (s b₀)) h).trans
      (hBranchPolynomialSection_functionField K i b₀)
  have hχ : BranchAlgebra ((affineChartFunctionFieldMap j').hom ∘ σ) ≃ₐ[X.functionField] L := by
    rw [hField]
    exact hBranchGenericFiberEquiv K i hζ
  let vT := v.map (algebraMap S T).toMonoidHom
  let rT := algebraMap S T ∘ r
  have hvT : σ (π 3) = (vT : T) := congrArg (algebraMap S T) hv
  let _ : Etale (cubeChartCoordinateMap K T rT) := he
  have h3 : IsUnit (3 : T) := by
    have h : IsUnit (algebraMap K T (3 : K)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map (algebraMap K T)
    simpa only [map_ofNat] using h
  letI : Algebra.Etale S T := Algebra.Etale.of_isLocalizationAway d
  refine ⟨{
    ring := CommRingCat.of T
    ground := inferInstance
    chart := j'
    chartOpenImmersion := inferInstance
    sourceNonempty := ⟨q⟩
    overGround := hMap
    polyRestriction := φ
    polyRestriction_comp := hj'
    branchSections := σ
    branchSections_eq := rfl
    genericFiber := hχ
    perm := π
    denominator := vT
    denominator_eq := hvT
    coordinates := rT
    active := B
    coordinate_eq := hr
    unit_off_active := hu
    three_isUnit := h3
    etaleCoordinates := he
    cotangentFrame := branchDifferentialBasis (S := T) b'
    cotangentFrame_eq := branchDifferentialBasis_apply (S := T) b' x' hb'
  }, ⟨q, trivial, hPoint⟩⟩

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchNormalization_smoothOfRelativeDimension_neighbourhood (i : MaximalChart)
    (p : Spec (CommRingCat.of (MvPolynomial (Fin 3) K))) {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    ∃ U : (toricScheme K).Opens, hBranchPolynomialChart K i p ∈ U ∧
      SmoothOfRelativeDimension 3 ((toricKummerCoverMap K (hBranchRatio K) ∣_ U) ≫ U.ι ≫ toricStructureMap K) := by
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood K i p hζ
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := C.etaleCoordinates
  exact ⟨C.chart ''ᵁ ⊤, hC,
    branchNormalization_smoothOfRelativeDimension_on_specChart K (toricScheme K) (KummerField (hBranchRatio K))
      (toricStructureMap K) C.ring C.chart C.overGround C.branchSections C.genericFiber
      C.perm C.denominator C.denominator_eq C.coordinates C.active C.coordinate_eq
      C.unit_off_active C.three_isUnit⟩

theorem hBranchNormalization_smooth_neighbourhood (i : MaximalChart)
    (p : Spec (CommRingCat.of (MvPolynomial (Fin 3) K))) {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    ∃ U : (toricScheme K).Opens, hBranchPolynomialChart K i p ∈ U ∧
      Smooth ((toricKummerCoverMap K (hBranchRatio K) ∣_ U) ≫ U.ι ≫ toricStructureMap K) := by
  obtain ⟨U, hU, h⟩ := hBranchNormalization_smoothOfRelativeDimension_neighbourhood K i p hζ
  letI := h
  exact ⟨U, hU, SmoothOfRelativeDimension.smooth 3 _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The constructed degree-27 normalization is smooth of relative dimension three. -/
theorem hBranchToricKummerCover_smoothOfRelativeDimension {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    SmoothOfRelativeDimension 3 (toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K) := by
  classical
  have h (x : toricScheme K) : ∃ U : (toricScheme K).Opens, x ∈ U ∧
      SmoothOfRelativeDimension 3 ((toricKummerCoverMap K (hBranchRatio K) ∣_ U) ≫ U.ι ≫ toricStructureMap K) := by
    obtain ⟨i, p, hp⟩ := hBranchPolynomialCharts_cover K x
    rw [← hp]
    exact hBranchNormalization_smoothOfRelativeDimension_neighbourhood K i p hζ
  choose U hx hSmooth using h
  have hCover : IsOpenCover U := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  let n := toricKummerCoverMap K (hBranchRatio K)
  let N := toricKummerCover K (hBranchRatio K)
  let C : N.OpenCover := N.openCoverOfIsOpenCover (fun i => n ⁻¹ᵁ U i) (hCover.comap n.base.hom)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.SmoothOfRelativeDimension.{u} 3) C).mpr
  intro i
  change SmoothOfRelativeDimension 3 ((n ⁻¹ᵁ U i).ι ≫ n ≫ toricStructureMap K)
  rw [← morphismRestrict_ι_assoc]
  exact hSmooth i

/-- The constructed degree-27 normalization is smooth over the ground field. -/
theorem hBranchToricKummerCover_smooth {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Smooth (toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K) := by
  letI := hBranchToricKummerCover_smoothOfRelativeDimension K hζ
  exact SmoothOfRelativeDimension.smooth 3 _

end

end Uniruledness.AbelianCover
