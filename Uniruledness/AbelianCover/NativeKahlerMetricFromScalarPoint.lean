import Uniruledness.AbelianCover.KahlerMetricFromChartForms
import Uniruledness.AbelianCover.CoordinateMetricGerms

/-!
# Transporting a Hermitian coordinate scalar point to a native metric
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousAlternatingMap Filter Matrix Set
open scoped BigOperators ComplexOrder ContDiff Manifold Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I]
private abbrev V := I → ℂ
private abbrev R := I × Fin 2 → ℝ
private abbrev Mat := Matrix I I ℂ
variable [TopologicalSpace M] [ChartedSpace (V (I := I)) M] [IsManifold 𝓘(ℝ,V (I := I)) ∞ M]
local notation "c" => (chartAt (V (I := I)) : M → OpenPartialHomeomorph M (V (I := I)))
private abbrev preferredDerivative (p q : M) (x : V (I := I)) := fderiv ℂ ((c p).symm.trans (c q)) x
local notation "A" => (preferredDerivative (I := I) (M := M))
private abbrev Metric := ContMDiffRiemannianMetric 𝓘(ℝ,V (I := I)) ∞ (V (I := I)) (TangentSpace (M := M) 𝓘(ℝ,V (I := I)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the Hermitian coordinate scalar of a Kähler form is negative at
one preferred chart point, its native smooth metric has a negative scalar
point in the actual preferred chart and with the prescribed coefficients. -/
theorem nativeKahlerMetric_negative_of_scalarPoint
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (hP : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x))
    (D : R (I := I) ≃L[ℝ] V (I := I)) (H : M → V (I := I) → Mat (I := I))
    (hPair : ∀ i x, x ∈ (c i).target → ∀ u v : V (I := I),
      kahlerMetricBilinearFormMap (η.val i x) u v = hermitianRealPair (H i x) u v)
    (hExists : ∃ q : M, ∃ hq : c q q ∈ (c q).target,
      let g := kahlerRealCoordinateMetric D (H q)
      coordinateScalarCurvature g (coordinateChristoffel g) (D.symm (c q q)) < 0) :
    ∃ G : Metric (I := I) (M := M),
      (∀ p y, D y ∈ (c p).target → riemannianMetricCoordinateMatrix G p D y = kahlerRealCoordinateMetric D (H p) y) ∧
      ∃ q : M, ∃ y : R (I := I), D y ∈ (c q).target ∧
        let g := riemannianMetricCoordinateMatrix G q D
        coordinateScalarCurvature g (coordinateChristoffel g) y < 0 := by
  obtain ⟨G,hG⟩ := exists_nativeKahlerMetric_of_chartForm hT η hJ hP
  have hMetric (p : M) (y : R (I := I)) (hy : D y ∈ (c p).target) :
      riemannianMetricCoordinateMatrix G p D y = kahlerRealCoordinateMetric D (H p) y := by
    ext a b
    rw [riemannianMetricCoordinateMatrix_apply,hG p (D y) hy]
    exact hPair p (D y) hy (D (Pi.single a 1)) (D (Pi.single b 1))
  obtain ⟨q,hq,hNeg⟩ := hExists
  let y := D.symm (c q q)
  have hy : D y ∈ (c q).target := by change D (D.symm (c q q)) ∈ _; rwa [D.apply_symm_apply]
  have hNear : ∀ᶠ z in 𝓝 y, D z ∈ (c q).target :=
    D.continuous.continuousAt.eventually ((c q).open_target.eventually_mem hy)
  have hGerm := hNear.mono fun z hz => hMetric q z hz
  exact ⟨G,hMetric,q,y,hy,lt_of_eq_of_lt (coordinateScalarCurvature_metric_congr hGerm) hNeg⟩

end

end Uniruledness.AbelianCover
