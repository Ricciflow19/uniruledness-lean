import Uniruledness.AbelianCover.NormalizationCanonicalCoordinatePositivity
import Uniruledness.AbelianCover.NormalizationExceptionalSingleRestriction
import Uniruledness.AbelianCover.NormalizationQWallDeckPeriods
import Uniruledness.AbelianCover.NormalizationWallSectionPeriod

/-!
# Exceptional divisor periods on the deck translates of the Q wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance qWallExceptionalDegreePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

local instance qWallExceptionalDegreeBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance qWallExceptionalDegreeBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup
private abbrev Sheet := ULift CoverCharacter
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev L := normalizationQWallDeckAffineLift
private abbrev d (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart

local instance qWallExceptionalDegreeCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (q : Z) := chartAt V q
private abbrev A := holomorphicAtlasDerivative c


private def sheetOrigin (R : NormalizationExceptionalDivisorAtlas) (a : Sheet) (g : G) : Prop :=
  normalizationComplexPointSupport (L g 0 0) ∈ (R.sheet a).ker.support

private theorem origin_in_chart_has_sheet {R : NormalizationExceptionalDivisorAtlas}
    {a : Sheet} {g : G} (hO : sheetOrigin R a g)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (F : ExceptionalSheetBoundaryAtlas R a) (i : R.indices) (hi : L g 0 0 ∈ (d R i).source) :
    i ∈ F.indices := by
  rcases hAdapted i with hOff | hData
  · exact (hOff _ hi ((normalizationQWallDeckAffineLift_mem_rayZero_iff g 0 0).mpr ⟨rfl, rfl⟩)).elim
  · refine (F.indices_iff i).mpr ⟨hData, ?_⟩
    by_contra hn
    exact (Classical.choice hData).avoidOtherSheets _ hi a (fun he => hn he.symm) hO

set_option backward.isDefEq.respectTransparency false in
private theorem qOrigin_mem_rayBoundary (a : Fin 6) (ha : a ∈ chartFacets 6) :
    toricComplexPointSupport (toricComplexVertexMap 6 (wallComplexAffineAxis 9 0 0)) ∈ rayBoundarySet ℂ a := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  rw [toricComplexVertexMap_mem_rayBoundary_iff]
  change MvPolynomial.aeval (wallComplexAffineAxis 9 0 0)
    (maximalChartRingEquiv ℂ 6 (rayEquation ℂ Finset.Subset.rfl (chartFacet 6 j))) = 0
  rw [maximalChartRingEquiv_rayEquation, MvPolynomial.aeval_X, wallComplexAffineAxis_apply]
  simp

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem origin_normalChart_vertex {R : NormalizationExceptionalDivisorAtlas}
    (g : G) (i : R.indices) (D : NormalizationRayZeroFrameData R i) (hi : L g 0 0 ∈ (d R i).source) :
    D.vertex = 6 := by
  let q := L g 0 0
  have hD := D.vertexProjection (d R i q) ((d R i).map_source hi)
  rw [(d R i).left_inv hi] at hD
  have hP : normalizationComplexProjection q = toricComplexVertexMap 6 (wallComplexAffineAxis 9 0 0) := by
    change normalizationComplexProjection (g • normalizationQWallAffineLift 0 0) = _
    rw [normalizationComplexDeck_proj, normalizationQWallAffineLift_projection]
    rfl
  have hR : chartFacets 6 ⊆ chartFacets D.vertex := by
    intro a ha
    by_contra hn
    have hMem := qOrigin_mem_rayBoundary a ha
    rw [← hP, hD, toricComplexVertexMap_mem_rayBoundary_iff, vertexChart_rayEquation_eq_one _ _ hn, map_one] at hMem
    exact one_ne_zero hMem
  exact (show ∀ i : MaximalChart, chartFacets 6 ⊆ chartFacets i → i = 6 by decide) D.vertex hR

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalCoordinate_eq_parameter {R : NormalizationExceptionalDivisorAtlas}
    (g : G) (i : R.indices) (D : NormalizationRayZeroFrameData R i) (hi : L g 0 0 ∈ (d R i).source)
    (z : ℂ) (hz : L g 0 z ∈ (d R i).source) :
    d R i (L g 0 z) D.index = z := by
  have hv := origin_normalChart_vertex g i D hi
  have hI : D.index = 0 := by
    have hh := D.facet_eq
    rw [hv] at hh
    exact (show ∀ j : Fin 3, chartFacet 6 j = 0 → j = 0 by decide) D.index hh
  have hD := D.vertexProjection (d R i (L g 0 z)) ((d R i).map_source hz)
  rw [(d R i).left_inv hz, hv] at hD
  have hP : normalizationComplexProjection (L g 0 z) = toricComplexVertexMap 6 (wallComplexAffineAxis 9 0 z) := by
    change normalizationComplexProjection (g • normalizationQWallAffineLift 0 z) = _
    rw [normalizationComplexDeck_proj, normalizationQWallAffineLift_projection]
    rfl
  have hCoord := (toricComplexVertexMap_openEmbedding 6).injective (hD.symm.trans hP)
  rw [hCoord, hI, wallComplexAffineAxis_apply]
  have hAxis : wallAxis 9 0 = 0 := by decide
  simp [hAxis]

private def sheetOrder (R : NormalizationExceptionalDivisorAtlas) (a : Sheet) (g : G) : ℕ :=
  if sheetOrigin R a g then 1 else 0

private theorem sheetSection_nonzero {R : NormalizationExceptionalDivisorAtlas}
    (a : Sheet) (g : G) (e : Fin 2) (i : R.indices) (z : ℂ) (hi : L g e z ∈ (d R i).source)
    (h : ¬ (sheetOrigin R a g ∧ e = 0 ∧ z = 0)) :
    (R.exceptionalSheetSection a).coefficient i (d R i (L g e z)) ≠ 0 := by
  apply R.exceptionalSheetSection_ne_zero a i (L g e z) hi
  intro hSupp
  have hBase := (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport (L g e z))).mpr ⟨a, hSupp⟩
  obtain ⟨rfl, rfl⟩ := (normalizationQWallDeckAffineLift_mem_rayZero_iff g e z).mp hBase
  exact h ⟨hSupp, rfl, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem adjustedSectionCoefficients (R : NormalizationExceptionalDivisorAtlas) (a : Sheet) (g : G)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    ∃ u : Fin 2 → R.indices → ℂ → ℂ,
      (∀ e i z, L g e z ∈ (d R i).source → AnalyticAt ℂ (u e i) z ∧ u e i z ≠ 0) ∧
      (∀ e i z, L g e z ∈ (d R i).source →
        (R.exceptionalSheetSection a).coefficient i (d R i (L g e z)) =
          z ^ (if e = 0 then sheetOrder R a g else 0) * u e i z) := by
  classical
  let F := Classical.choice (R.exceptionalSheetBoundaryAtlas_nonempty hAdapted a)
  let C (e : Fin 2) (i : R.indices) (z : ℂ) := (R.exceptionalSheetSection a).coefficient i (d R i (L g e z))
  have hChart (e : Fin 2) (i : R.indices) (z : ℂ) (hi : L g e z ∈ (d R i).source) :
      AnalyticAt ℂ (d R i ∘ L g e) z :=
    normalizationWallAffineParameter_analyticAt_refinedChart (R.analyticChart i) (L g e) z
      (normalizationQWallDeckAffineLift_chart_analyticAt g e) hi
  have hC (e : Fin 2) (i : R.indices) (z : ℂ) (hi : L g e z ∈ (d R i).source) :
      AnalyticAt ℂ (C e i) z :=
    by
      let T : ℂ → V := d R i ∘ L g e
      have hS : AnalyticAt ℂ ((R.exceptionalSheetSection a).coefficient i) (T z) :=
        (R.exceptionalSheetSection a).analyticAt i _ ((d R i).map_source hi)
      change AnalyticAt ℂ ((R.exceptionalSheetSection a).coefficient i ∘ T) z
      exact hS.comp (hChart e i z hi)
  by_cases hO : sheetOrigin R a g
  · let u (e : Fin 2) (i : R.indices) (z : ℂ) : ℂ :=
      if he : e = 0 then
        if hi : L g 0 0 ∈ (d R i).source then
          (F.normalSectionUnit ⟨i, origin_in_chart_has_sheet hO hAdapted F i hi⟩ (d R i (L g e z)))⁻¹
        else C e i z / z
      else C e i z
    refine ⟨u, ?_, ?_⟩
    · intro e i z hi
      by_cases he : e = 0
      · subst e
        by_cases hI : L g 0 0 ∈ (d R i).source
        · let j : F.indices := ⟨i, origin_in_chart_has_sheet hO hAdapted F i hI⟩
          have hU := F.normalSectionUnit_analyticAt_ne_zero j (d R i (L g 0 z)) ((d R i).map_source hi)
          let T : ℂ → V := d R i ∘ L g 0
          have hUn : AnalyticAt ℂ (F.normalSectionUnit j) (T z) := hU.1
          have hAn : AnalyticAt ℂ (F.normalSectionUnit j ∘ T) z := hUn.comp (hChart 0 i z hi)
          simpa only [u, dite_eq_left rfl, dite_eq_left hI] using ⟨hAn.inv hU.2, inv_ne_zero hU.2⟩
        · have hz : z ≠ 0 := fun hz => hI (hz ▸ hi)
          have hNe := sheetSection_nonzero a g 0 i z hi (fun hp => hz hp.2.2)
          simpa only [u, dite_eq_left rfl, dite_eq_right hI] using
            ⟨(hC 0 i z hi).div analyticAt_id hz, div_ne_zero hNe hz⟩
      · simpa only [u, dite_eq_right he] using ⟨hC e i z hi,
          sheetSection_nonzero a g e i z hi (fun hp => he hp.2.1)⟩
    · intro e i z hi
      change C e i z = _
      by_cases he : e = 0
      · subst e
        simp only [sheetOrder, hO, ite_true, pow_one, u, dite_eq_left rfl]
        by_cases hI : L g 0 0 ∈ (d R i).source
        · rw [dite_eq_left hI]
          let j : F.indices := ⟨i, origin_in_chart_has_sheet hO hAdapted F i hI⟩
          have h := F.section_mul_normalSectionUnit j (d R i (L g 0 z)) ((d R i).map_source hi)
          have hz := normalCoordinate_eq_parameter g i (F.data j) hI z hi
          change C 0 i z * F.normalSectionUnit j (d R i (L g 0 z)) = _ at h
          rw [hz] at h
          exact (eq_mul_inv_iff_mul_eq₀ (F.normalSectionUnit_analyticAt_ne_zero j _ ((d R i).map_source hi)).2).mpr h
        · have hz : z ≠ 0 := fun hz => hI (hz ▸ hi)
          rw [dite_eq_right hI, mul_comm, div_mul_cancel₀ _ hz]
      · simp [u, he]
  · refine ⟨C, ?_, ?_⟩
    · intro e i z hi
      exact ⟨hC e i z hi, sheetSection_nonzero a g e i z hi (fun hp => hO hp.1)⟩
    · intro e i z hi
      by_cases he : e = 0 <;> simp [C, sheetOrder, hO, he]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An exceptional sheet has degree one on a Q-wall lift if the lift starts on
that sheet and degree zero otherwise. -/
theorem NormalizationExceptionalDivisorAtlas.qWallDeckPeriod_exceptional (R : NormalizationExceptionalDivisorAtlas)
    (a : Sheet) (g : G)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    -(1 / (4 * Real.pi)) * normalizationQWallDeckDeRhamPeriod g (R.curvatureClassOrdinary a) =
      if normalizationComplexPointSupport (L g 0 0) ∈ (R.sheet a).ker.support then 1 else 0 := by
  classical
  obtain ⟨u, hU, hS⟩ := adjustedSectionCoefficients R a g hAdapted
  have h := normalizationWallDeRhamPeriod_of_section_order R.analyticChart R.cover
    (R.exceptionalSheetMetric a) (R.exceptionalSheetSection a)
    (fun i j x hx => (R.exceptionalSheetTransition_analyticAt_ne_zero a i j x hx).1)
    (fun i j x hx => (R.exceptionalSheetTransition_analyticAt_ne_zero a i j x hx).2)
    (L g) (normalizationQWallDeckAffineLift_chart_analyticAt g) (normalizationQWallDeckAffineLift_inv g)
    (sheetOrder R a g) u hU hS
  change -(1 / (4 * Real.pi)) * normalizationQWallDeckDeRhamPeriod g (R.curvatureClassOrdinary a) =
    (sheetOrder R a g : ℝ) at h
  simpa only [sheetOrder, sheetOrigin, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each exceptional sheet is the origin of exactly one deck translate of the Q wall. -/
def NormalizationExceptionalDivisorAtlas.qWallDeckSheetEquiv (R : NormalizationExceptionalDivisorAtlas) :
    G ≃ Sheet := by
  have hSheet (g : G) : ∃ a, sheetOrigin R a g := by
    exact (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport (L g 0 0))).mp
      ((normalizationQWallDeckAffineLift_mem_rayZero_iff g 0 0).mpr ⟨rfl, rfl⟩)
  let e (g : G) := (hSheet g).choose
  have hLabel (g : G) : sheetOrigin R (e g) g := (hSheet g).choose_spec
  have hOnto (a : Sheet) : ∃ g, e g = a := by
    obtain ⟨g, hg⟩ := R.exists_qWallDeckOrigin a
    refine ⟨g, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (R.disjointSupport hne) (hLabel g) hg
  have hCard : Fintype.card G = Fintype.card Sheet := by
    rw [← Nat.card_eq_fintype_card, normalizationComplexDeckGroup_card, Fintype.card_ulift, coverCharacter_card]
  exact Equiv.ofBijective e ((Fintype.bijective_iff_surjective_and_card e).mpr ⟨hOnto, hCard⟩)

theorem NormalizationExceptionalDivisorAtlas.qWallDeckSheetEquiv_iff (R : NormalizationExceptionalDivisorAtlas)
    (g : G) (a : Sheet) :
    R.qWallDeckSheetEquiv g = a ↔ normalizationComplexPointSupport (L g 0 0) ∈ (R.sheet a).ker.support := by
  have hSheet (g : G) : ∃ a, sheetOrigin R a g :=
    (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport (L g 0 0))).mp
      ((normalizationQWallDeckAffineLift_mem_rayZero_iff g 0 0).mpr ⟨rfl, rfl⟩)
  have hLabel : sheetOrigin R (R.qWallDeckSheetEquiv g) g := (hSheet g).choose_spec
  constructor
  · intro h
    rwa [h] at hLabel
  · intro h
    by_contra hNe
    exact Set.disjoint_left.mp (R.disjointSupport hNe) hLabel h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Positivity on the 27 lifted Q walls gives a positive second toric coordinate. -/
theorem NormalizationExceptionalDivisorAtlas.secondToricCoordinate_pos_of_kahler
    (R : NormalizationExceptionalDivisorAtlas)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    {α : AtlasDeRhamTwo c A} (hα : α ∈ kahlerChartClasses c A)
    (x y z : ℝ) (u : Sheet → ℝ) (hu : ∑ a, u a = 0)
    (hCoords : (-4 * Real.pi) • normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover α =
      R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) :
    0 < y := by
  classical
  let B : AtlasDeRhamTwo c A :=
    x • normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 2) +
      y • normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨0, 1, 0⟩) +
      z • normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 5)
  let e := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover
  let S (a : Sheet) : AtlasDeRhamTwo c A := R.curvatureClassOrdinary a
  let E : AtlasDeRhamTwo (d R) (holomorphicAtlasDerivative (d R)) →ₗ[ℝ] AtlasDeRhamTwo c A :=
    e.symm.toLinearMap
  have hBack (v : AtlasDeRhamTwo c A) : E (e v) = v := e.symm_apply_apply v
  have hToric (D : InvariantDivisor) : E (R.adaptedToricDivisorCurvatureClass D) =
      normalizationToricDivisorCurvatureClassOrdinary D := by
    rw [R.adaptedToricDivisorCurvatureClass_eq_ordinary]
    exact hBack _
  have hSumE : E (∑ a : Sheet, u a • R.curvatureClass a) = ∑ a : Sheet, u a • S a := by
    rw [_root_.map_sum E]
    apply Finset.sum_congr rfl
    intro a _
    exact E.map_smul (u a) (R.curvatureClass a)
  have hOrd : (-4 * Real.pi) • α = B + ∑ a, u a • S a := by
    have h := congrArg E hCoords
    change E ((-4 * Real.pi) • e α) = E
      (R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) at h
    simp only [E.map_smul, hBack, E.map_add, hSumE, adaptedToricBackground, hToric] at h
    exact h
  let j := R.qWallDeckSheetEquiv
  let F (g : G) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ := (-(1 / (4 * Real.pi)) : ℝ) • normalizationQWallDeckDeRhamPeriod g
  have hF (g : G) : F g ((-4 * Real.pi) • α) = normalizationQWallDeckDeRhamPeriod g α := by
    change -(1 / (4 * Real.pi)) * normalizationQWallDeckDeRhamPeriod g ((-4 * Real.pi) • α) = _
    rw [map_smul, smul_eq_mul, ← mul_assoc]
    have hP : (-(1 / (4 * Real.pi)) : ℝ) * (-4 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hP, one_mul]
  have hT (g : G) : F g B = y := by
    have hSame : normalizationQWallDeckDeRhamPeriod g B = normalizationQWallDeRhamPeriod B := by
      simp only [B, map_add, map_smul, normalizationQWallDeckDeRhamPeriod_toricDivisor]
    change -(1 / (4 * Real.pi)) * normalizationQWallDeckDeRhamPeriod g B = _
    rw [hSame]
    exact normalizationQWallDeRhamPeriod_toricBackground x y z
  have hE (g : G) (a : Sheet) : F g (S a) = if a = j g then 1 else 0 := by
    have h := R.qWallDeckPeriod_exceptional a g hAdapted
    change -(1 / (4 * Real.pi)) * normalizationQWallDeckDeRhamPeriod g (R.curvatureClassOrdinary a) = _
    rw [h, ← R.qWallDeckSheetEquiv_iff, (show j g = a ↔ a = j g from eq_comm)]
    by_cases he : a = j g <;> simp [he]
  have hEach (g : G) : 0 < y + u (j g) := by
    have h := congrArg (F g) hOrd
    rw [hF, (F g).map_add, hT, _root_.map_sum (F g)] at h
    simp only [(F g).map_smul, smul_eq_mul, hE] at h
    have hSum : (∑ a, u a * (if a = j g then 1 else 0)) = u (j g) := by
      rw [Finset.sum_eq_single (j g)]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    rw [hSum] at h
    rw [← h]
    exact normalizationQWallDeckDeRhamPeriod_pos g hα
  have hTotal := Finset.sum_pos (s := (Finset.univ : Finset G)) (fun g _ => hEach g) Finset.univ_nonempty
  rw [Finset.sum_add_distrib, Equiv.sum_comp j u, hu, add_zero, Finset.sum_const, nsmul_eq_mul] at hTotal
  exact pos_of_mul_pos_right hTotal (Nat.cast_nonneg _)

end

end Uniruledness.AbelianCover
