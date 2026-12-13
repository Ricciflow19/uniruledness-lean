import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.NormalizationComplexBranchInertia

/-!
# The actual deck action in mixed cubic coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The diagonal multipliers in the three radical ratios visible in
an affine chart of the normalization. -/
def normalizationDeckRadicalRatios (g : NormalizationComplexDeckGroup)
    (π : Equiv.Perm (Fin 4)) : V :=
  fun j => (homogeneousMultiplier g (π j.castSucc) : ℂ) / (homogeneousMultiplier g (π 3) : ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- When both points lie in one mixed cubic chart, their coordinates
differ by the diagonal action on the active ramified coordinates. -/
theorem NormalizationComplexAnalyticChart.deck_mixedCubicCoordinates
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode)
    (g : NormalizationComplexDeckGroup) {v : V} (hv : v ∈ A.chart.target)
    (hg : g • A.chart.symm v ∈ A.chart.source) :
    A.chart (g • A.chart.symm v) =
      mixedCubicCoordinateScale B (normalizationDeckRadicalRatios g A.radicalOrder) v := by
  let w := A.chart (g • A.chart.symm v)
  let m := normalizationDeckRadicalRatios g A.radicalOrder
  have hw : w ∈ A.chart.target := A.chart.map_source hg
  have hInv : A.chart.symm w = g • A.chart.symm v := A.chart.left_inv hg
  obtain ⟨a, ha, hA, _, _⟩ := toricComplexPoints_has_analytic_vertex_transitions
  have hBaseChart (r : V) : A.baseChart r = a A.baseIndex r := by
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    exact Subtype.ext ((A.baseChart_schemePoint r).symm.trans (hA A.baseIndex r))
  have hBaseEq : (A.decode w).1 = (A.decode v).1 := by
    apply (ha A.baseIndex).injective
    rw [← hBaseChart, ← hBaseChart, ← A.base_coordinate _ hw, ← A.base_coordinate _ hv,
      hInv, normalizationComplexDeck_proj]
  have hRadicalEq : (A.decode w).2 = m * (A.decode v).2 := by
    apply (branchComplexProjectiveChart_isOpenEmbedding A.radicalOrder).injective
    rw [← A.radical_coordinate _ hw, hInv]
    change complexProjectiveDiagonal (homogeneousMultiplier g) (A.chart.symm v).val.2 =
      branchComplexProjectiveChart A.radicalOrder (m * (A.decode v).2)
    rw [A.radical_coordinate _ hv, branchComplexProjectiveChart_diagonal]
    rfl
  have hDecode : A.decode w = ((A.decode v).1, m * (A.decode v).2) :=
    Prod.ext hBaseEq hRadicalEq
  calc
    w = A.encode (A.decode w) := (A.encode_decode _ hw).symm
    _ = mixedCubicCoordinateScale B m (A.encode (A.decode v)) := by
      rw [hDecode]
      exact hScale m (A.decode v)
    _ = _ := by rw [A.encode_decode _ hv]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of a deck transformation in a common mixed cubic
chart is the constant diagonal linear map on the ramified coordinates. -/
theorem NormalizationComplexAnalyticChart.deck_mixedCubicCoordinates_hasFDerivAt
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode)
    (g : NormalizationComplexDeckGroup) {v : V} (hv : v ∈ A.chart.target)
    (hg : g • A.chart.symm v ∈ A.chart.source) :
    HasFDerivAt (fun w => A.chart (g • A.chart.symm w))
      (mixedCubicCoordinateScale B (normalizationDeckRadicalRatios g A.radicalOrder)) v := by
  have hDeck : Continuous (fun q : normalizationComplexPoints => g • q) := continuous_const_smul g
  have hNear : ∀ᶠ w in 𝓝 v, g • A.chart.symm w ∈ A.chart.source :=
    (hDeck.continuousAt.comp (A.chart.symm.continuousAt hv)).eventually
      (A.chart.open_source.eventually_mem hg)
  apply (mixedCubicCoordinateScale B (normalizationDeckRadicalRatios g A.radicalOrder)).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [A.chart.open_target.eventually_mem hv, hNear] with w hw hgw
  exact A.deck_mixedCubicCoordinates B hScale g hw hgw

/-- Scaling just one of the three coordinates of the mixed cubic chart. -/
def cubicSingleCoordinateRotation (j : Fin 3) (m : ℂ) : V →L[ℂ] V :=
  mixedCubicCoordinateScale {j} (fun _ => m)

/-- Inertia rescales exactly the chart coordinate of its branch. -/
theorem normalizationBranchInertia_mixedCoordinateScale
    (π : Equiv.Perm (Fin 4)) (B : Finset (Fin 3)) {j : Fin 3} (hj : j ∈ B)
    (μ : rootsOfUnity 3 ℂ) :
    mixedCubicCoordinateScale B (normalizationDeckRadicalRatios
      (normalizationComplexBranchMultiplier (π j.castSucc) μ) π) =
        cubicSingleCoordinateRotation j μ.val := by
  have hp : π 3 ≠ π j.castSucc := fun h => Fin.castSucc_ne_last j (π.injective h).symm
  ext v k
  have h (k : Fin 3) : normalizationDeckRadicalRatios
      (normalizationComplexBranchMultiplier (π j.castSucc) μ) π k =
        if k = j then (μ.val : ℂ) else 1 := by
    rw [normalizationDeckRadicalRatios, normalizationComplexBranchMultiplier_ratio _ _ _ hp]
    simp only [Equiv.apply_eq_iff_eq, Fin.castSucc_inj]
  by_cases hk : k = j
  · subst k
    simp [cubicSingleCoordinateRotation, mixedCubicCoordinateScale, hj, h]
  · by_cases hB : k ∈ B <;>
      simp [cubicSingleCoordinateRotation, mixedCubicCoordinateScale, hB, hk, h]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Inertia fixes the point when the corresponding radical vanishes. -/
theorem NormalizationComplexAnalyticChart.branchInertia_fixes
    (A : NormalizationComplexAnalyticChart) {q : normalizationComplexPoints} (hq : q ∈ A.chart.source)
    {j : Fin 3} (hj : (A.decode (A.chart q)).2 j = 0) (μ : rootsOfUnity 3 ℂ) :
    normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ • q = q := by
  let b := A.radicalOrder j.castSucc
  let g := normalizationComplexBranchMultiplier b μ
  have hRad := A.radical_coordinate (A.chart q) (A.chart.map_source hq)
  rw [A.chart.left_inv hq] at hRad
  have hp : A.radicalOrder 3 ≠ b :=
    fun h => Fin.castSucc_ne_last j (A.radicalOrder.injective h).symm
  apply (normalizationComplexDeck_smul_eq_self_iff g q _ _ hRad).mpr
  intro k hk
  have hkj : k ≠ j := fun he => hk (he.symm ▸ hj)
  have hb : A.radicalOrder k.castSucc ≠ b :=
    fun he => hkj (Fin.castSucc_inj.mp (A.radicalOrder.injective he))
  have hRatio : (homogeneousMultiplier g (A.radicalOrder k.castSucc) : ℂ) /
      (homogeneousMultiplier g (A.radicalOrder 3) : ℂ) = 1 := by
    rw [normalizationComplexBranchMultiplier_ratio b _ _ hp μ, if_neg hb]
  apply Units.ext
  simpa only [one_mul] using
    (div_eq_iff (homogeneousMultiplier g (A.radicalOrder 3)).ne_zero).mp hRatio

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every point of the actual normalization, each ramified coordinate
is rotated by its branch inertia and the other local coordinates are fixed. -/
theorem normalizationComplexPoint_has_inertia_linearization (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart),
      q ∈ A.chart.source ∧
      (∀ᶠ v in 𝓝 (A.chart q), e (A.decode v).1 = mixedCubicBaseCoordinates B v) ∧
      ∀ j ∈ B, ∀ μ : rootsOfUnity 3 ℂ,
        (fun v => A.chart (normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc) μ •
          A.chart.symm v)) =ᶠ[𝓝 (A.chart q)] cubicSingleCoordinateRotation j μ.val := by
  obtain ⟨B, e, A, hq, _, _, _, _, hProj, hScale, hRoots⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding q
  refine ⟨B, e, A, hq, hProj, ?_⟩
  intro j hj μ
  let b := A.radicalOrder j.castSucc
  let g := normalizationComplexBranchMultiplier b μ
  have hCenter : A.chart q ∈ A.chart.target := A.chart.map_source hq
  have hFix : g • q = q := A.branchInertia_fixes hq ((hRoots j).mpr hj) μ
  have hDeck : Continuous (fun r : normalizationComplexPoints => g • r) := continuous_const_smul g
  have hSource : g • A.chart.symm (A.chart q) ∈ A.chart.source := by
    rw [A.chart.left_inv hq, hFix]
    exact hq
  have hNear := (hDeck.continuousAt.comp (A.chart.symm.continuousAt hCenter)).eventually
    (A.chart.open_source.eventually_mem hSource)
  filter_upwards [A.chart.open_target.eventually_mem hCenter, hNear] with v hv hgv
  exact (A.deck_mixedCubicCoordinates B hScale g hv hgv).trans
    (congrArg (fun L : V →L[ℂ] V => L v) (normalizationBranchInertia_mixedCoordinateScale A.radicalOrder B hj μ))

end

end Uniruledness.AbelianCover
