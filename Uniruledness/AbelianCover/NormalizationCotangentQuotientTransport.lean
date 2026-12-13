import Uniruledness.AbelianCover.NormalizationCotangentQuotientPullback
import Uniruledness.AbelianCover.ToricAnalyticBranchDLogTransport
import Uniruledness.AbelianCover.ToricAnalyticBranchTwistTransport

/-!
# Cartier compatibility of the actual unramified cotangent quotients
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

/-- The value of the descended form in any unramified projection chart. -/
def IsUnramifiedVertexCotangentQuotient (i : MaximalChart) (a : CoverCharacter) (U : Opens Y)
    (ω : holomorphicCotangentSections c (f.frameHom U)) (η : V → Ω) : Prop :=
  ∀ (A : NormalizationComplexAnalyticChart),
    (∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q) →
    ∀ (z : V), toricComplexVertexMap i z ∈ (U : Set Y) ∩ toricComplexBranchComplement →
    z ∈ A.chart.target →
    ∀ hP : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z,
    η z = (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a)⁻¹ •
      normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a vertex quotient gives the coefficient of the same
section in any projection chart of the receiving vertex. -/
theorem IsUnramifiedVertexCotangentQuotient.transport_evaluate
    (a : CoverCharacter) (U : Opens Y) (ω : holomorphicCotangentSections c (f.frameHom U))
    (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J)
    {ρ : V → Ω} (hρ : IsUnramifiedVertexCotangentQuotient j a U ω ρ)
    (z : V) (hz : z ∈ overlap i J ∩ toricAnalyticUnbranchedCoordinates i)
    (hzU : toricComplexVertexMap i z ∈ U)
    (A : NormalizationComplexAnalyticChart) (hIndex : A.baseIndex = i)
    (hCoord : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
    (hzA : z ∈ A.chart.target)
    (hi : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z) :
    (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hi a)⁻¹ •
      normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z =
      toricAnalyticTransportCovector (liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩) i j ρ z := by
  let T := toricAnalyticVertexCoordinates i j
  let w := T z
  have hZ : toricComplexVertexMap j w = toricComplexVertexMap i z :=
    (toricAnalyticVertexCoordinates_spec i j J hj hz.1).1
  have hUnram : toricComplexVertexMap i z ∈ toricComplexBranchComplement :=
    (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mpr hz.2
  have hj' : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap j w :=
    hi.trans hZ.symm
  have hwU : toricComplexVertexMap j w ∈ (U : Set Y) ∩ toricComplexBranchComplement :=
    hZ.symm ▸ ⟨hzU, hUnram⟩
  have hZA : A.chart.symm z ∈ f.frameHom U := by
    change normalizationComplexProjection (A.chart.symm z) ∈ U
    rwa [hi]
  obtain ⟨_, hPull⟩ := normalizationAnalyticCotangentUnramifiedQuotient_pullback j a U ω ρ hρ A z w
    ⟨hzA, hZA⟩ hwU hj'
  let P := normalizationProjectionInVertex j ∘ A.chart.symm
  have hNear : P =ᶠ[𝓝 z] T := by
    have hSource (x : V) (hx : x ∈ A.chart.target) :
        normalizationComplexProjection (A.chart.symm x) ∈ (toricComplexVertexChart i).source := by
      have hBase := A.base_coordinate x hx
      rw [normalizationChart_baseChart_eq_vertexMap] at hBase
      rw [hBase, hIndex, toricComplexVertexChart_source]
      exact mem_range_self _
    filter_upwards [A.chart.open_target.eventually_mem hzA] with x hx
    have he := hCoord (A.chart.symm x) (A.chart.map_target hx)
    rw [A.chart.right_inv hx] at he
    have hInv' := (toricComplexVertexChart i).left_inv (hSource x hx)
    change toricComplexVertexMap i (normalizationProjectionInVertex i (A.chart.symm x)) =
      normalizationComplexProjection (A.chart.symm x) at hInv'
    rw [he] at hInv'
    exact congrArg (toricComplexVertexChart j) hInv'.symm
  let m := toricComplexBranchFrameChange i j z
  let v := normalizationVertexCharacterFrameValue j w (A.chart.symm z) hj' a
  have hv : v ≠ 0 := normalizationVertexCharacterFrameValue_ne_zero j w _ hj' hwU.2 a
  have hFrame : normalizationVertexCharacterFrameValue i z (A.chart.symm z) hi a =
      m ^ characterDegree a * v :=
    normalizationVertexCharacterFrameValue_changeFrame i j z w _ hi hj' a
  change _ = (toricComplexDivisorFrameChange _ i j z)⁻¹ • (ρ w).comp (fderiv ℂ T z)
  rw [toricComplexDivisorFrameChange_negativeH (characterDegree a) i j z w hZ.symm, hPull, hFrame]
  change (m ^ characterDegree a * v)⁻¹ • (v • (ρ w).comp (fderiv ℂ P z)) = _
  rw [hNear.fderiv_eq, mul_inv_rev, smul_smul, mul_comm v⁻¹, mul_assoc, inv_mul_cancel₀ hv, mul_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Dividing the actual cotangent character by the holomorphic
character frame gives covectors with the negative H transition law. -/
theorem IsUnramifiedVertexCotangentQuotient.transport
    (a : CoverCharacter) (U : Opens Y) (ω : holomorphicCotangentSections c (f.frameHom U))
    (i j : MaximalChart) (J : Finset MaximalChart) (hj : j ∈ J)
    (hU : ∀ z ∈ overlap i J, toricComplexVertexMap i z ∈ U)
    {η ρ : V → Ω} (hη : IsUnramifiedVertexCotangentQuotient i a U ω η)
    (hρ : IsUnramifiedVertexCotangentQuotient j a U ω ρ) :
    EqOn η (toricAnalyticTransportCovector (liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩) i j ρ)
      (overlap i J ∩ toricAnalyticUnbranchedCoordinates i) := by
  intro z hz
  have hUnram : toricComplexVertexMap i z ∈ toricComplexBranchComplement :=
    (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mpr hz.2
  obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective (toricComplexVertexMap i z)
  obtain ⟨A, hA, hIndex, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q (hq.symm ▸ hUnram) z hq
  have hAt : A.chart q = z := by
    rw [← hCoord q hA, normalizationProjectionInVertex, hq, toricComplexVertexChart_apply_vertexMap]
  have hzA : z ∈ A.chart.target := hAt ▸ A.chart.map_source hA
  have hqA : A.chart.symm z = q := hAt ▸ A.chart.left_inv hA
  have hi : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z :=
    (congrArg normalizationComplexProjection hqA).trans hq
  have hzU := hU z hz.1
  exact (hη A hCoord z ⟨hzU, hUnram⟩ hzA hi).trans
    (hρ.transport_evaluate a U ω i j J hj z hz hzU A hIndex hCoord hzA hi)

end

end Uniruledness.AbelianCover
