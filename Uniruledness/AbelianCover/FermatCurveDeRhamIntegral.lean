import Uniruledness.AppendixA.ComplexSegreTopology
import Uniruledness.AbelianCover.ComplexCurveDeRhamIntegral
import Uniruledness.AbelianCover.FermatPowerComplexPoints
import Uniruledness.AbelianCover.FermatTranslationManifold
import Uniruledness.AbelianCover.HolomorphicLinearChartRestriction

/-!
# A compact integration atlas for the Fermat curve
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Set Uniruledness.AppendixA
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve

local instance fermatCurveIntegrationCharted : ChartedSpace ℂ E := fermatTranslationChartedSpace
local instance fermatCurveIntegrationManifold : IsManifold (𝓘(ℝ, ℂ)) ω E := fermatTranslationChartedSpace_isManifold ℝ
local instance fermatCurveIntegrationProjectiveT2 : T2Space (ℙ ℂ (Fin 3 → ℂ)) := complexProjectivization_t2Space (Fin 3)

/-- A finite family of Fermat translation charts with a smooth partition. -/
structure FermatCurveIntegrationAtlas where
  indices : Finset E
  analysisChart : indices → FermatProjectiveTranslationChart
  weight : indices → E → ℝ
  weight_nonneg : ∀ i q, 0 ≤ weight i q
  weight_sum : ∀ q, ∑ i, weight i q = 1
  weight_support : ∀ i, tsupport (weight i) ⊆ (analysisChart i).chart.source
  weight_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => weight j ((analysisChart i).chart.symm x))
    (analysisChart i).chart.target

set_option backward.isDefEq.respectTransparency false in
theorem fermatCurveIntegrationAtlas_nonempty : Nonempty FermatCurveIntegrationAtlas := by
  classical
  let C (p : E) := (fermatProjectiveComplexCurve_has_translationChart p).choose
  have hC (p : E) : p ∈ (C p).chart.source :=
    (fermatProjectiveComplexCurve_has_translationChart p).choose_spec
  have hCover : (univ : Set E) ⊆ ⋃ p : E, (C p).chart.source :=
    fun p _ => mem_iUnion_of_mem p (hC p)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : E => (C p).chart.source)
    (fun p => (C p).chart.open_source) hCover
  let c (i : t) := (C i.val).chart
  have hFiniteCover : (univ : Set E) ⊆ ⋃ i : t, (c i).source := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit, hmem⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hmem
  have hAtlas (i : t) : c i ∈ IsManifold.maximalAtlas (𝓘(ℝ, ℂ)) ∞ E :=
    IsManifold.chart_mem_maximalAtlas i.val
  obtain ⟨p, hn, ho, hp, hs⟩ := exists_finite_smooth_chart_partition_infty c hAtlas hFiniteCover
  exact ⟨⟨t, (fun i => C i.val), p, hn, ho, hp, hs⟩⟩

namespace FermatCurveIntegrationAtlas

variable (F : FermatCurveIntegrationAtlas)

/-- The coordinate maps of this integration atlas. -/
abbrev chart (i : F.indices) := (F.analysisChart i).chart

theorem transition_analyticAt (i j : F.indices) (z : ℂ)
    (hz : z ∈ ((F.chart i).symm.trans (F.chart j)).source) :
    AnalyticAt ℂ ((F.chart i).symm.trans (F.chart j)) z := by
  have h := F.analysisChart i |>.overlap_eventuallyEq_translation (F.analysisChart j)
    ((F.chart i).symm z) ((F.chart i).map_target hz.1) hz.2
  rw [(F.chart i).right_inv hz.1] at h
  obtain ⟨b, hb⟩ := h
  exact (analyticAt_id.add (analyticAt_const (v := b))).congr hb.symm

/-- The period in the complex orientation of the whole Fermat curve. -/
def integral : AtlasDeRhamTwo F.chart (holomorphicAtlasDerivative F.chart) →ₗ[ℝ] ℝ :=
  complexCurveDeRhamIntegral F.chart F.weight F.weight_support
    (fun i j => (F.weight_smooth i j).of_le (by simp)) F.weight_sum F.transition_analyticAt

theorem integral_mk (η : closedChartTwoForms F.chart (holomorphicAtlasDerivative F.chart)) :
    F.integral (Submodule.Quotient.mk η) =
      ∑ i, ∫ x in (F.chart i).target, F.weight i ((F.chart i).symm x) * η.val i x Complex.basisOneI :=
  rfl

private theorem exists_weight_pos (q : E) : ∃ i, 0 < F.weight i q := by
  by_contra! h
  have hZero (i : F.indices) : F.weight i q = 0 := le_antisymm (h i) (F.weight_nonneg i q)
  simpa only [hZero, Finset.sum_const_zero, zero_ne_one] using F.weight_sum q

/-- A positive real two-form has positive period on the compact curve. -/
theorem integral_pos_of_positive (η : closedChartTwoForms F.chart (holomorphicAtlasDerivative F.chart))
    (hPos : ∀ i x, x ∈ (F.chart i).target → 0 < η.val i x Complex.basisOneI) :
    0 < F.integral (Submodule.Quotient.mk η) := by
  let q : E := fermatProjectiveCyclicChart 0 ⟨(-1, 0), by
    change (-1 : ℂ) ^ 3 + (0 : ℂ) ^ 3 = -1
    norm_num⟩
  obtain ⟨i, hi⟩ := F.exists_weight_pos q
  have hq : q ∈ (F.chart i).source := F.weight_support i (subset_closure hi.ne')
  let x := F.chart i q
  have hx : x ∈ (F.chart i).target := (F.chart i).map_source hq
  have hW : 0 < F.weight i ((F.chart i).symm x) := by
    change 0 < F.weight i ((F.chart i).symm (F.chart i q))
    rwa [(F.chart i).left_inv hq]
  exact complexCurveDeRhamIntegral_pos_of_density F.chart F.weight F.weight_support
    (fun i j => (F.weight_smooth i j).of_le (by simp)) F.weight_sum F.transition_analyticAt η
    F.weight_nonneg (fun j y hy => (hPos j y hy).le) i x hx hW (hPos i x hx)

/-- The period is positive on every Kähler class of the Fermat curve. -/
theorem integral_pos_of_kahler (a : AtlasDeRhamTwo F.chart (holomorphicAtlasDerivative F.chart))
    (ha : a ∈ kahlerChartClasses F.chart (holomorphicAtlasDerivative F.chart)) :
    0 < F.integral a := by
  obtain ⟨η, _, hη, rfl⟩ := ha
  apply F.integral_pos_of_positive
  intro i x hx
  have hBasis : (Complex.basisOneI : Fin 2 → ℂ) = ![1, Complex.I] := Complex.coe_basisOneI
  rw [hBasis]
  simpa using hη i x hx 1 one_ne_zero

end FermatCurveIntegrationAtlas

end

end Uniruledness.AbelianCover
