import Uniruledness.AbelianCover.NormalizationToricRayAffineGenerator
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product normal coordinates for the actual exceptional preimage
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory MeasureTheory Set Uniruledness.AppendixA

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W := (Fin 2 → ℂ) × ℂ

/-- Separate one toric affine coordinate from its two complementary
coordinates, placing the normal coordinate in the second factor. -/
def rayZeroNormalProductEquiv (k : Fin 3) : V ≃L[ℂ] W :=
  (show V ≃ₗ[ℂ] W from
    { toFun := fun z => (fun j => z (k.succAbove j), z k)
      invFun := fun w j => if h : j = k then w.2 else w.1 ((finSuccAboveEquiv k).symm ⟨j, h⟩)
      left_inv := by
        intro z
        funext j
        by_cases hj : j = k
        · simp [hj]
        · have h := congrArg Subtype.val ((finSuccAboveEquiv k).apply_symm_apply ⟨j, hj⟩)
          change k.succAbove ((finSuccAboveEquiv k).symm ⟨j, hj⟩) = j at h
          simp [hj, h]
      right_inv := by
        intro w
        apply Prod.ext
        · funext j
          have h := (finSuccAboveEquiv k).symm_apply_apply j
          simp [Fin.succAbove_ne, ← finSuccAboveEquiv_apply, h]
        · simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

/-- The normal coordinate of the inverse product coordinates is their
second component. -/
theorem rayZeroNormalProductEquiv_symm_apply_normal (k : Fin 3) (z : W) :
    (rayZeroNormalProductEquiv k).symm z k = z.2 := by
  have h := congrArg Prod.snd ((rayZeroNormalProductEquiv k).apply_symm_apply z)
  exact h

/-- Reordering the normal coordinate preserves the product Haar volume. -/
theorem rayZeroNormalProductEquiv_measurePreserving (k : Fin 3) :
    MeasurePreserving (rayZeroNormalProductEquiv k) (volume : Measure V) (volume : Measure W) := by
  change MeasurePreserving (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℂ) k) _ _
  exact Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℂ) k)

/-- The product coordinates of an unramified chart retain the same
domain in the normalization. -/
def normalizationRayZeroProductChart (A : NormalizationComplexAnalyticChart) (k : Fin 3) :
    OpenPartialHomeomorph M W :=
  A.chart.transHomeomorph (rayZeroNormalProductEquiv k).toHomeomorph

theorem normalizationRayZeroProductChart_source (A : NormalizationComplexAnalyticChart) (k : Fin 3) :
    (normalizationRayZeroProductChart A k).source = A.chart.source := by
  simp [normalizationRayZeroProductChart]

/-- The algebraic support of a point in the vertex chart lies in the
scheme-open preimage of that chart. -/
theorem normalizationComplexPointSupport_mem_vertex (q : M) (i : MaximalChart) (z : V)
    (h : normalizationComplexProjection q = toricComplexVertexMap i z) :
    normalizationComplexPointSupport q ∈ p ⁻¹ᵁ toricCechChartOpen ℂ i := by
  letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
  change p (normalizationComplexPointSupport q) ∈ (maximalChartInclusion ℂ i).opensRange
  rw [normalizationComplexPointSupport_projection_in_vertex q i z h, hBranchPolynomialChart]
  exact ⟨(complexAffinePoint z ≫ Spec.map (CommRingCat.ofHom (maximalChartRingEquiv ℂ i).toRingHom))
    (IsLocalRing.closedPoint ℂ), rfl⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the exceptional preimage has product coordinates in
which an actual affine generator of the pullback ideal is the normal variable. -/
theorem normalizationComplexPoint_has_rayZeroProductEquation_withVertex (q : M)
    (hq : p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0) :
    ∃ (A : NormalizationComplexAnalyticChart) (i : MaximalChart) (k : Fin 3),
      q ∈ (normalizationRayZeroProductChart A k).source ∧
        (normalizationRayZeroProductChart A k q).2 = 0 ∧
      normalizationComplexPointSupport q ∈ p ⁻¹ᵁ toricCechChartOpen ℂ i ∧
      chartFacet i k = 0 ∧
      (∀ y ∈ A.chart.target, normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i y) ∧
      ∀ {U : Z.Opens} (hU : IsAffineOpen U) (_hRef : U ≤ p ⁻¹ᵁ toricCechChartOpen ℂ i),
        ∃ r : Γ(Z, U), ((rayBoundaryIdeal ℂ 0).comap p).ideal ⟨U, hU⟩ = Ideal.span {r} ∧
          ∀ z ∈ (normalizationRayZeroProductChart A k).target,
            ∀ hZ : normalizationComplexPointSupport ((normalizationRayZeroProductChart A k).symm z) ∈ U,
              normalizationAffineOpenEvaluation hU ((normalizationRayZeroProductChart A k).symm z) hZ r = z.2 := by
  obtain ⟨i, x, hx⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1
    (normalizationComplexProjection q)
  have hProj := normalizationComplexPointSupport_projection_in_vertex q i x hx.symm
  obtain ⟨k, hk, hX⟩ := (toricComplexChartEvaluation_mem_rayZero_iff i x).mp (hProj ▸ hq)
  obtain ⟨A, hA, hAx, hBase⟩ := normalizationComplexPoint_has_rayZeroProjectionChart q i k hk x hX hx.symm
  let D := normalizationRayZeroProductChart A k
  let e := rayZeroNormalProductEquiv k
  refine ⟨A, i, k, (normalizationRayZeroProductChart_source A k).symm ▸ hA, ?_,
    normalizationComplexPointSupport_mem_vertex q i x hx.symm, hk, hBase, ?_⟩
  · change (A.chart q) k = 0
    rw [hAx, hX]
  · intro U hU hRef
    obtain ⟨r, hr, hEval⟩ := normalizationAffineOpen_toricRayGenerator i 0 hU hRef
    refine ⟨r, hr, fun z hz hZ => ?_⟩
    have hz' : e.symm z ∈ A.chart.target := by
      exact hz
    have hP : normalizationComplexProjection (D.symm z) = toricComplexVertexMap i (e.symm z) := hBase _ hz'
    have hVal := hEval (D.symm z) hZ (e.symm z) hP
    change normalizationAffineOpenEvaluation hU (D.symm z) hZ r =
      MvPolynomial.aeval (e.symm z) (maximalChartRingEquiv ℂ i (rayEquation ℂ Finset.Subset.rfl 0)) at hVal
    rw [← hk, maximalChartRingEquiv_rayEquation, MvPolynomial.aeval_X,
      rayZeroNormalProductEquiv_symm_apply_normal] at hVal
    exact hVal

/-- The pulled-back ray-zero ideal has an actual affine generator
whose evaluated coefficient is the normal product coordinate. -/
theorem normalizationComplexPoint_has_rayZeroProductEquation (q : M)
    (hq : p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0) :
    ∃ (A : NormalizationComplexAnalyticChart) (i : MaximalChart) (k : Fin 3),
      q ∈ (normalizationRayZeroProductChart A k).source ∧
        (normalizationRayZeroProductChart A k q).2 = 0 ∧
      normalizationComplexPointSupport q ∈ p ⁻¹ᵁ toricCechChartOpen ℂ i ∧
      ∀ {U : Z.Opens} (hU : IsAffineOpen U) (_hRef : U ≤ p ⁻¹ᵁ toricCechChartOpen ℂ i),
        ∃ r : Γ(Z, U), ((rayBoundaryIdeal ℂ 0).comap p).ideal ⟨U, hU⟩ = Ideal.span {r} ∧
          ∀ z ∈ (normalizationRayZeroProductChart A k).target,
            ∀ hZ : normalizationComplexPointSupport ((normalizationRayZeroProductChart A k).symm z) ∈ U,
              normalizationAffineOpenEvaluation hU ((normalizationRayZeroProductChart A k).symm z) hZ r = z.2 := by
  obtain ⟨A, i, k, hA, h0, hCenter, _, _, hR⟩ :=
    normalizationComplexPoint_has_rayZeroProductEquation_withVertex q hq
  exact ⟨A, i, k, hA, h0, hCenter, hR⟩

end

end Uniruledness.AbelianCover
