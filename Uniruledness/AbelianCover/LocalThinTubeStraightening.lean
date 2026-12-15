import Uniruledness.AbelianCover.ThinTubeBlockLimitExtension
import Uniruledness.AbelianCover.ThinTubeSliceStraightening
import Uniruledness.AbelianCover.PositiveScalarCurvatureChartGluing
import Uniruledness.AbelianCover.BlockPositiveDefinite

/-! Straightening an actual thin slice to a local product through a PSC collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J

/-- A smooth convex interpolation of two positive definite slices gives a
smooth positive definite collar metric with the specified scalar curvature. -/
theorem collarCoordinateMetric_blend_positiveSmoothAt {L : Type*} [Fintype L] [DecidableEq L]
    (G P : V L → Matrix L L ℝ) (τ : ℝ → ℝ) (s : ℝ) (q : V L)
    (hGPD : (G q).PosDef) (hPPD : (P q).PosDef)
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) q)
    (hP : ∀ i j, ContDiffAt ℝ ∞ (fun z => P z i j) q)
    (hτ : ContDiffAt ℝ ∞ τ s) (hRange : τ s ∈ Icc (0 : ℝ) 1)
    (hScalar : let h := collarCoordinateMetric (fun t z => (1 - τ t) • G z + τ t • P z)
      0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s q)) :
    positiveSmoothCoordinateMetricAt
      (collarCoordinateMetric (fun t z => (1 - τ t) • G z + τ t • P z)) (collarCoordinatePoint s q) := by
  have hSlicePD : ((1 - τ s) • G q + τ s • P q).PosDef := by
    by_cases hτs : τ s = 1
    · simpa only [hτs, sub_self, zero_smul, one_smul, zero_add] using hPPD
    · exact (hGPD.smul (sub_pos.mpr (lt_of_le_of_ne hRange.2 hτs))).add_posSemidef
        (hPPD.posSemidef.smul hRange.1)
  have hBlend (i j : L) : ContDiffAt ℝ ∞
      (fun p : ℝ × V L => ((1 - τ p.1) • G p.2 + τ p.1 • P p.2) i j) (s, q) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hτ' : ContDiffAt ℝ ∞ (fun p : ℝ × V L => τ p.1) (s, q) := hτ.comp (s, q) contDiffAt_fst
    exact ((contDiffAt_const.sub hτ').mul ((hG i j).comp (s, q) contDiffAt_snd)).add
      (hτ'.mul ((hP i j).comp (s, q) contDiffAt_snd))
  refine ⟨?_, ?_, hScalar⟩
  · simpa only [collarCoordinateMetric, collarCoordinateComponents_point] using
      fromBlocks_zero_posDef Matrix.PosDef.one hSlicePD
  · exact fun i j => collarCoordinateMetric_contDiffAt _ _ _
      (fun a b => by simpa only [collarCoordinateComponents_point] using hBlend a b) i j

set_option maxHeartbeats 2200000 in
/-- For a sufficiently thin actual slice, a slow interpolation to the exact
product has positive scalar curvature. The overlap metrics are exact at both
ends and the interpolated metric is smooth and positive definite. -/
theorem thinTubeStraightening_eventually_exists_positiveSmooth_local_collar
    (G : ℝ → Slice I J → Matrix (I ⊕ J) (I ⊕ J) ℝ)
    (A : ℝ → Slice I J → Matrix I I ℝ) (C : ℝ → Slice I J → Matrix I J ℝ)
    (B : ℝ → Slice I J → Matrix J J ℝ) (a : V I → Matrix I I ℝ) (b : V J → Matrix J J ℝ)
    (z₀ : Slice I J) {β : ℝ} (hβ : 0 < β)
    (hG : (fun p : Param I J => G p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => thinTubeSliceMetric A C B p.1 p.2)
    (hGPD : ∀ᶠ r in 𝓝 0, r ≠ 0 → (G r z₀).PosDef)
    (hA₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = a (firstCoordinateProjection z))
    (hB₀ : ∀ᶠ z in 𝓝 z₀, B 0 z = b (secondCoordinateProjection z))
    (hSymm : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), (∀ i j, A p.1 p.2 i j = A p.1 p.2 j i) ∧
      ∀ i j, B p.1 p.2 i j = B p.1 p.2 j i)
    (haSymm : ∀ z i j, a z i j = a z j i) (hbSymm : ∀ z i j, b z i j = b z j i)
    (hA : ∀ i j, ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (fun q : Param I J => A q.1 q.2 i j) p)
    (hC : ∀ i j, ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (fun q : Param I J => C q.1 q.2 i j) p)
    (hB : ∀ i j, ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (fun q : Param I J => B q.1 q.2 i j) p)
    (ha : ∀ i j, ContDiffAt ℝ ∞ (fun z => a z i j) (firstCoordinateProjection z₀))
    (hb : ∀ i j, ContDiffAt ℝ ∞ (fun z => b z i j) (secondCoordinateProjection z₀))
    (haPD : (a (firstCoordinateProjection z₀)).PosDef) (hbPD : (b (secondCoordinateProjection z₀)).PosDef)
    (hPos : β < coordinateScalarCurvature a (coordinateChristoffel a) (firstCoordinateProjection z₀)) :
    ∀ᶠ r in 𝓝 0, r ≠ 0 → ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ s, τ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 0 → τ s = 0) ∧ (∀ s, T ≤ s → τ s = 1) ∧
      let P := productCoordinateMetric (fun x => r ^ 2 • a x) b
      let h := collarCoordinateMetric (fun t z => (1 - τ t) • G r z + τ t • P z)
      (∀ s, positiveSmoothCoordinateMetricAt h (collarCoordinatePoint s z₀)) ∧
      (∀ s ≤ 0, ∀ z, h (collarCoordinatePoint s z) = collarCoordinateMetric (fun _ => G r) (collarCoordinatePoint s z)) ∧
      ∀ s ≥ T, ∀ z, h (collarCoordinatePoint s z) = collarCoordinateMetric (fun _ => P) (collarCoordinatePoint s z) := by
  classical
  let A' := thinTubeLimitBlockExtension A (a ∘ firstCoordinateProjection)
  let B' := thinTubeLimitBlockExtension B (b ∘ secondCoordinateProjection)
  have hA' : (fun p : Param I J => A' p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => A p.1 p.2 :=
    thinTubeLimitBlockExtension_eventuallyEq A (a ∘ firstCoordinateProjection) z₀ hA₀
    (hSymm.mono fun _ h => h.1)
  have hB' : (fun p : Param I J => B' p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => B p.1 p.2 :=
    thinTubeLimitBlockExtension_eventuallyEq B (b ∘ secondCoordinateProjection) z₀ hB₀
    (hSymm.mono fun _ h => h.2)
  have hA'₀ (z : Slice I J) : A' 0 z = a (firstCoordinateProjection z) := by
    change thinTubeLimitBlockExtension A (a ∘ firstCoordinateProjection) 0 z = _
    rw [thinTubeLimitBlockExtension_zero]
    exact coordinateSymmetricPart_eq _ (haSymm _)
  have hB'₀ (z : Slice I J) : B' 0 z = b (secondCoordinateProjection z) := by
    change thinTubeLimitBlockExtension B (b ∘ secondCoordinateProjection) 0 z = _
    rw [thinTubeLimitBlockExtension_zero]
    exact coordinateSymmetricPart_eq _ (hbSymm _)
  have hDetA := (Matrix.isUnit_iff_isUnit_det _).mp haPD.isUnit
  have hDetB := (Matrix.isUnit_iff_isUnit_det _).mp hbPD.isUnit
  have hStraight := thinTubeStraightening_eventually_exists_positiveScalarCurvature_collar A' C B' a b
    (K := {z₀}) isCompact_singleton hβ hA'₀ hB'₀
    (thinTubeLimitBlockExtension_symm A _) (thinTubeLimitBlockExtension_symm B _) haSymm hbSymm
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸
      (((hA i j).self_of_nhds.of_le (by simp)).congr_of_eventuallyEq (hA'.mono fun _ h => congrFun (congrFun h i) j)))
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸ (hC i j).self_of_nhds.of_le (by simp))
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸
      (((hB i j).self_of_nhds.of_le (by simp)).congr_of_eventuallyEq (hB'.mono fun _ h => congrFun (congrFun h i) j)))
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸ (ha i j).of_le (by simp))
    (fun q hq i j => (mem_singleton_iff.mp hq).symm ▸ (hb i j).of_le (by simp))
    (fun q hq => (mem_singleton_iff.mp hq).symm ▸ hDetA) (fun q hq => (mem_singleton_iff.mp hq).symm ▸ hDetB)
    (fun q hq => (mem_singleton_iff.mp hq).symm ▸ hPos)
  have hG' : (fun p : Param I J => G p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => thinTubeSliceMetric A' C B' p.1 p.2 := by
    filter_upwards [hG, hA', hB'] with p hp ha hb
    simp only [hp, thinTubeSliceMetric, ha, hb]
  have hSmooth : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ i j,
      ContDiffAt ℝ ∞ (fun q : Param I J => G q.1 q.2 i j) p := by
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hA i),
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hB i),
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hC i), hG.eventuallyEq_nhds] with p ha hb hc hp
    intro i j
    exact (thinTubeSliceMetric_contDiffAt A C B ∞ p ha hc hb i j).congr_of_eventuallyEq
      (hp.mono fun q h => congrFun (congrFun h i) j)
  have hIncl : Tendsto (fun r : ℝ => (r, z₀)) (𝓝 0) (𝓝 (0, z₀)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hStraight, hIncl.eventually hSmooth, hIncl.eventually hG'.eventuallyEq_nhds, hGPD]
    with r hS hSmoothr hEqr hPD hr
  obtain ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hScalar⟩ := hS hr
  let P := productCoordinateMetric (fun x => r ^ 2 • a x) b
  let h := collarCoordinateMetric (fun t z => (1 - τ t) • G r z + τ t • P z)
  let h' := collarCoordinateMetric (fun t => thinTubeStraightenedSliceMetric A' C B' a b (τ t) r)
  have hEqFixed : G r =ᶠ[𝓝 z₀] thinTubeSliceMetric A' C B' r :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hEqr
  have hProd : (P z₀).PosDef := fromBlocks_zero_posDef (haPD.smul (sq_pos_of_ne_zero hr)) hbPD
  have hProdSmooth (i j : I ⊕ J) : ContDiffAt ℝ ∞ (fun z => P z i j) z₀ := by
    rcases i with i | i <;> rcases j with j | j
    · exact contDiffAt_const.mul ((ha i j).comp z₀ (firstCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt)
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact (hb i j).comp z₀ (secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt
  refine ⟨T, τ, hT, hτ, hRange, hInner, hOuter, ?_, ?_, ?_⟩
  · intro s
    have hC : Tendsto (collarCoordinateComponents (I := I ⊕ J)) (𝓝 (collarCoordinatePoint s z₀)) (𝓝 (s, z₀)) := by
      simpa only [collarCoordinateComponents_point] using
        (collarCoordinateComponents (I := I ⊕ J)).continuous.continuousAt.tendsto (x := collarCoordinatePoint s z₀)
    have hEg : h =ᶠ[𝓝 (collarCoordinatePoint s z₀)] h' := by
      have hT : Tendsto (fun z => (collarCoordinateComponents z).2) (𝓝 (collarCoordinatePoint s z₀)) (𝓝 z₀) :=
        continuous_snd.continuousAt.tendsto.comp hC
      filter_upwards [hT.eventually hEqFixed] with z hz
      simp only [h, h', collarCoordinateMetric, thinTubeStraightenedSliceMetric_eq_blend, hz, P]
    have hGsm (i j : I ⊕ J) : ContDiffAt ℝ ∞ (fun z => G r z i j) z₀ :=
      (hSmoothr i j).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)
    apply collarCoordinateMetric_blend_positiveSmoothAt (G r) P τ s z₀ (hPD hr) hProd hGsm hProdSmooth
      hτ.contDiffAt (hRange s)
    change 0 < coordinateScalarCurvature h (coordinateChristoffel h) (collarCoordinatePoint s z₀)
    rw [coordinateScalarCurvature_metric_congr hEg]
    exact hScalar s z₀ (mem_singleton z₀)
  · intro s hs z
    simp only [collarCoordinateMetric, collarCoordinateComponents_point, hInner s hs, sub_zero, one_smul,
      zero_smul, add_zero]
  · intro s hs z
    simp only [collarCoordinateMetric, collarCoordinateComponents_point, hOuter s hs, sub_self, zero_smul,
      one_smul, zero_add]

end

end Uniruledness.AbelianCover
