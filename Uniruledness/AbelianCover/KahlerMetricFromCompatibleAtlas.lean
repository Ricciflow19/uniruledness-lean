import Uniruledness.AbelianCover.KahlerMetricFromChartForms
import Uniruledness.AbelianCover.AtlasKahlerClassChartChange

/-!
# The native metric of a Kähler form on a compatible holomorphic atlas
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousAlternatingMap ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "c" => (chartAt E : M → OpenPartialHomeomorph M E)
private abbrev Metric := ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace (M := M) 𝓘(ℝ,E))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compatible holomorphic cover can be used to define a native
smooth Kähler metric, whose actual chart tensor is the pullback of the
given local metric tensor on every overlap. -/
theorem exists_nativeKahlerMetric_of_compatibleAtlas
    (d : J → OpenPartialHomeomorph M E) (s : M → J)
    (hCC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hDD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
    (hCD : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → AnalyticAt ℂ ((c i).symm.trans (d j)) x)
    (hDC : ∀ i j x, x ∈ ((d i).symm.trans (c j)).source → AnalyticAt ℂ ((d i).symm.trans (c j)) x)
    (hs : ∀ p, p ∈ (d (s p)).source)
    (η : closedChartTwoForms d (holomorphicAtlasDerivative d))
    (hJ : η ∈ realOneOneChartForms d (holomorphicAtlasDerivative d))
    (hP : ∀ i x, x ∈ (d i).target → PositiveOnComplexLines (η.val i x)) :
    ∃ G : Metric (E := E) (M := M),
      ∀ p j x, x ∈ ((c p).symm.trans (d j)).source →
        let P := (c p).symm.trans (d j)
        let L := (fderiv ℂ P x).restrictScalars ℝ
        tangentMetricChartForm G p ((c p).symm x) =
          (kahlerMetricBilinearFormMap (η.val j (P x))).bilinearComp L L := by
  let θ := closedChartTwoForms_change hCC hDD hCD hs η
  have hValue (p : M) (j : J) (x : E) (hx : x ∈ ((c p).symm.trans (d j)).source) :
      let P := (c p).symm.trans (d j)
      θ.val p x = (η.val j (P x)).compContinuousLinearMap ((fderiv ℂ P x).restrictScalars ℝ) := by
    let P := (c p).symm.trans (d j)
    have h := (atlasChartForm_change_eventuallyEq hDD hCD hs (closedChartTwoForms_compatible η) p j x hx).self_of_nhds
    change θ.val p x = (η.val j (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) at h
    rw [(hCD p j x hx).differentiableAt.fderiv_restrictScalars ℝ] at h
    exact h
  have hJ' : θ ∈ realOneOneChartForms c (holomorphicAtlasDerivative c) := by
    intro p x hx u v
    let j := s ((c p).symm x)
    let P := (c p).symm.trans (d j)
    let L := fderiv ℂ P x
    have hD : x ∈ P.source := ⟨hx,hs _⟩
    have hy : P x ∈ (d j).target := (d j).map_source hD.2
    have h := hValue p j x hD
    rw [h]
    have hApply (a b : E) : ((L.restrictScalars ℝ) ∘ ![a,b]) = ![L a,L b] := by
      funext k
      fin_cases k <;> rfl
    change η.val j (P x) ((L.restrictScalars ℝ) ∘ ![Complex.I • u,Complex.I • v]) =
      η.val j (P x) ((L.restrictScalars ℝ) ∘ ![u,v])
    rw [hApply,hApply,L.map_smul,L.map_smul]
    exact hJ j (P x) hy (L u) (L v)
  have hP' : ∀ p x, x ∈ (c p).target → PositiveOnComplexLines (θ.val p x) := by
    intro p x hx
    let j := s ((c p).symm x)
    let P := (c p).symm.trans (d j)
    have ht : x ∈ P.source := ⟨hx,hs _⟩
    have hy : P x ∈ (d j).target := (d j).map_source ht.2
    have hR : P x ∈ ((d j).symm.trans (c p)).source :=
      ⟨hy, by
        change (d j).symm (d j ((c p).symm x)) ∈ (c p).source
        rw [(d j).left_inv (hs _)]
        exact (c p).map_target hx⟩
    rw [hValue p j x ht]
    exact positiveOnComplexLines_pullback (hP j (P x) hy) _
      (analyticChartTransition_fderiv_injective (c p) (d j) x ht (hCD p j x ht) (hDC j p (P x) hR))
  obtain ⟨G,hG⟩ := exists_nativeKahlerMetric_of_chartForm hCC θ hJ' hP'
  refine ⟨G,?_⟩
  intro p j x hx
  dsimp only
  rw [hG p x hx.1,hValue p j x hx,kahlerMetricBilinearFormMap_pullback]

end

end Uniruledness.AbelianCover
