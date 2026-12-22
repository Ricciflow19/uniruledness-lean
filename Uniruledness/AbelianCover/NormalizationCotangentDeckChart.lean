import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDeckPullback
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentChartCoordinates
import Uniruledness.AbelianCover.NormalizationDeckMixedCubicCoordinates

/-!
# Deck pullback written in a single mixed cubic chart
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace
open scoped Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev D (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (D p).chart

private theorem normChartTransition (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (c j)) x :=
  (D i).transition_analyticAt (D j) x hx.1 hx.2

private theorem chosenChart_source (p : Z) : p ∈ (c p).source :=
  (normalizationComplexPoint_has_analyticChart p).choose_spec

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Deck pullback in compatible auxiliary source and target charts. -/
theorem normalizationAnalyticCotangentDeckPullback_apply_auxiliaryCharts
    (A B : NormalizationComplexAnalyticChart) (g : NormalizationComplexDeckGroup)
    (U : Opens Z) (hU : MapsTo (fun p : Z => g • p) (U : Set Z) U)
    (b : holomorphicCotangentSections c U) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U)
    (hg : g • A.chart.symm x ∈ B.chart.source) :
    let S := fun y => B.chart (g • A.chart.symm y)
    normalizationAnalyticCotangentChartCoordinates A U
      (normalizationAnalyticCotangentDeckPullback g U hU b) x =
      (normalizationAnalyticCotangentChartCoordinates B U b (S x)).comp (fderiv ℂ S x) := by
  let φ (p : Z) := g • p
  let i := A.chart.symm x
  let j := φ i
  let P := A.chart.symm.trans (c i)
  let Q := c j ∘ φ ∘ (c i).symm
  let S (y : V) := B.chart (φ (A.chart.symm y))
  let T := B.chart.symm.trans (c j)
  have hi : A.chart.symm x ∈ (c i).source := chosenChart_source i
  have hj : φ (A.chart.symm x) ∈ (c j).source := chosenChart_source j
  have hiInv : (c i).symm (P x) = A.chart.symm x := (c i).left_inv hi
  have hjInv : B.chart.symm (S x) = φ (A.chart.symm x) := B.chart.left_inv hg
  have hPx : P x ∈ cotangentChartDomain c U i := by
    refine ⟨(c i).map_source hi, ?_⟩
    change (c i).symm (P x) ∈ U
    rw [hiInv]
    exact hx.2
  have hSx : S x ∈ holomorphicCotangentExtraChartDomain B.chart U := by
    refine ⟨B.chart.map_source hg, ?_⟩
    change B.chart.symm (S x) ∈ U
    rw [hjInv]
    exact hU hx.2
  have hExtra (C : NormalizationComplexAnalyticChart) (b' : holomorphicCotangentSections c U) (k : Z) (v : V)
      (hv : v ∈ holomorphicCotangentExtraChartDomain C.chart U) (hk : C.chart.symm v ∈ (c k).source) :
      let L := C.chart.symm.trans (c k)
      normalizationAnalyticCotangentChartCoordinates C U b' v =
        (holomorphicCotangentCoordinates c U b' k (L v)).comp (fderiv ℂ (L : V → V) v) :=
    holomorphicCotangentExtraChartCoordinates_eq C.chart id normChartTransition
      (fun k z hz => C.transition_analyticAt (D k) z hz.1 hz.2) chosenChart_source b' k v hv hk
  have hPull := normalizationAnalyticCotangentDeckPullback_apply_chart g U hU b i j (P x)
    hPx (by rw [hiInv]; exact hj)
  have hEq : Q (P x) = T (S x) := by
    change c j (φ ((c i).symm (P x))) = c j (B.chart.symm (S x))
    rw [hiInv, hjInv]
  have hNear : Q ∘ (P : V → V) =ᶠ[𝓝 x] (T : V → V) ∘ S := by
    have hContinuous : ContinuousAt (φ ∘ A.chart.symm) x :=
      (continuous_const_smul g).continuousAt.comp (A.chart.symm.continuousAt hx.1)
    filter_upwards [P.open_source.eventually_mem (show x ∈ P.source from ⟨hx.1, hi⟩),
      hContinuous.eventually (B.chart.open_source.eventually_mem hg)] with y hy hy'
    have hiy : A.chart.symm y ∈ (c i).source := hy.2
    have hjy : φ (A.chart.symm y) ∈ B.chart.source := hy'
    change c j (φ ((c i).symm (c i (A.chart.symm y)))) =
      c j (B.chart.symm (B.chart (φ (A.chart.symm y))))
    rw [(c i).left_inv hiy, B.chart.left_inv hjy]
  have hDP := A.transition_analyticAt (D i) x hx.1 hi
  have hPj : φ ((c i).symm (P x)) ∈ (c j).source := by
    rw [hiInv]
    exact hj
  have hDQ : AnalyticAt ℂ Q (P x) :=
    (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j (P x) hPx.1 hPj
  have hDS : AnalyticAt ℂ S x :=
    A.transition_analyticAt_of_diagonal B φ (continuous_const_smul g) (homogeneousMultiplier g)
      (normalizationComplexDeck_proj g) (fun _ => rfl) x hx.1 hg
  have hDT := B.transition_analyticAt (D j) (S x) hSx.1 (by rw [hjInv]; exact hj)
  have hChain :
      (fderiv ℂ Q (P x)).comp (fderiv ℂ (P : V → V) x) =
        (fderiv ℂ (T : V → V) (S x)).comp (fderiv ℂ S x) :=
    (fderiv_comp x hDQ.differentiableAt hDP.differentiableAt).symm.trans
      ((hNear.fderiv_eq (𝕜 := ℂ)).trans (fderiv_comp x hDT.differentiableAt hDS.differentiableAt))
  change normalizationAnalyticCotangentChartCoordinates A U
    (normalizationAnalyticCotangentDeckPullback g U hU b) x =
      (normalizationAnalyticCotangentChartCoordinates B U b (S x)).comp (fderiv ℂ S x)
  rw [hExtra A _ i x hx hi, hExtra B _ j (S x) hSx (by rw [hjInv]; exact hj), hPull]
  change ((holomorphicCotangentCoordinates c U b j (Q (P x))).comp
    (fderiv ℂ Q (P x))).comp (fderiv ℂ (P : V → V) x) =
      ((holomorphicCotangentCoordinates c U b j (T (S x))).comp
        (fderiv ℂ (T : V → V) (S x))).comp (fderiv ℂ S x)
  rw [hEq, ContinuousLinearMap.comp_assoc, hChain, ContinuousLinearMap.comp_assoc]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual cotangent pullback can also be computed in a common
auxiliary mixed cubic chart. -/
theorem normalizationAnalyticCotangentDeckPullback_apply_mixedChart
    (A : NormalizationComplexAnalyticChart) (g : NormalizationComplexDeckGroup)
    (U : Opens Z) (hU : MapsTo (fun p : Z => g • p) (U : Set Z) U)
    (b : holomorphicCotangentSections c U) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U)
    (hg : g • A.chart.symm x ∈ A.chart.source) :
    let S := fun y => A.chart (g • A.chart.symm y)
    normalizationAnalyticCotangentChartCoordinates A U
      (normalizationAnalyticCotangentDeckPullback g U hU b) x =
      (normalizationAnalyticCotangentChartCoordinates A U b (S x)).comp (fderiv ℂ S x) :=
  normalizationAnalyticCotangentDeckPullback_apply_auxiliaryCharts A A g U hU b x hx hg

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a common mixed cubic chart the pullback of analytic cotangent
sections uses the constant diagonal derivative of the deck action. -/
theorem normalizationAnalyticCotangentDeckPullback_mixedCubic
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode)
    (g : NormalizationComplexDeckGroup) (U : Opens Z)
    (hU : MapsTo (fun p : Z => g • p) (U : Set Z) U)
    (b : holomorphicCotangentSections c U) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U)
    (hg : g • A.chart.symm x ∈ A.chart.source) :
    let L := mixedCubicCoordinateScale B (normalizationDeckRadicalRatios g A.radicalOrder)
    normalizationAnalyticCotangentChartCoordinates A U
      (normalizationAnalyticCotangentDeckPullback g U hU b) x =
      (normalizationAnalyticCotangentChartCoordinates A U b (L x)).comp L := by
  have h := normalizationAnalyticCotangentDeckPullback_apply_mixedChart A g U hU b x hx hg
  dsimp only at h ⊢
  rw [(A.deck_mixedCubicCoordinates_hasFDerivAt B hScale g hx.1 hg).fderiv,
    A.deck_mixedCubicCoordinates B hScale g hx.1 hg] at h
  exact h

end

end Uniruledness.AbelianCover
