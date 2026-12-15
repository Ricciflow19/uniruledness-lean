import Uniruledness.AbelianCover.RealLinearManifoldModel
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility

/-! Native PSC metrics under a linear change of manifold model. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Set
open scoped ContDiff Manifold

noncomputable section

variable {I E M : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev V := I → ℝ
private abbrev NativeMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace (M := M) 𝓘(ℝ, E))

private theorem riemannianMetricCoordinateMatrix_linearChartChange
    (g : NativeMetric E M) (e : (V (I := I)) ≃L[ℝ] E) (p p' q : M)
    (hq : q ∈ (chartAt E p).source) (hq' : q ∈ (chartAt E p').source) :
    letI := realLinearChartedSpace (M := M) e.symm
    coordinateMetricPullback (riemannianMetricCoordinateMatrix g p' e)
        (realCoordinateChartChange (I := I) p p') (chartAt (V (I := I)) p q) =
      riemannianMetricCoordinateMatrix g p e (chartAt (V (I := I)) p q) := by
  let := realLinearChartedSpace (M := M) e.symm
  let a := chartAt E p
  let b := chartAt E p'
  let x := e.symm (a q)
  let y := e.symm (b q)
  let F := realCoordinateChartChange (I := I) p p'
  let D := tangentCoordChange 𝓘(ℝ, E) p p' q
  have hF : F x = y := by
    change e.symm (b (a.symm (e x))) = y
    simp only [x, y, e.apply_symm_apply, a.left_inv hq]
  have hD : HasFDerivAt (b ∘ a.symm) D (a q) := by
    have hSrc : q ∈ (extChartAt 𝓘(ℝ, E) p).source ∩ (extChartAt 𝓘(ℝ, E) p').source := by
      simpa only [extChartAt_source] using show q ∈ a.source ∩ b.source from ⟨hq, hq'⟩
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) hSrc
    rw [show Set.range 𝓘(ℝ, E) = univ by simp [modelWithCornersSelf_coe], hasFDerivWithinAt_univ] at h
    exact h
  have hFD : fderiv ℝ F x = (e.symm : E →L[ℝ] V (I := I)).comp (D.comp (e : V (I := I) →L[ℝ] E)) := by
    have h : HasFDerivAt (b ∘ a.symm) D (e x) := by simpa only [x, e.apply_symm_apply] using hD
    have h' := h.comp x e.hasFDerivAt
    exact (e.symm.hasFDerivAt.comp x h').fderiv
  have hT (v : E) : tangentCoordChange 𝓘(ℝ, E) p' q q (D v) = tangentCoordChange 𝓘(ℝ, E) p q q v :=
    tangentCoordChange_comp (by
      rw [extChartAt_source, extChartAt_source, extChartAt_source]
      exact ⟨⟨hq, hq'⟩, mem_chart_source E q⟩)
  change coordinateMetricPullback (riemannianMetricCoordinateMatrix g p' e) F x =
    riemannianMetricCoordinateMatrix g p e x
  ext i j
  rw [coordinateMetricPullback_apply, hFD, hF, riemannianMetricCoordinateMatrix_pair,
    riemannianMetricCoordinateMatrix_apply]
  change tangentMetricChartForm g p' (b.symm (e y))
      (e (e.symm (D (e (Pi.single i 1))))) (e (e.symm (D (e (Pi.single j 1))))) =
    tangentMetricChartForm g p (a.symm (e x)) (e (Pi.single i 1)) (e (Pi.single j 1))
  simp only [x, y, e.apply_symm_apply, a.left_inv hq, b.left_inv hq']
  rw [tangentMetricChartForm_apply g p' q hq', tangentMetricChartForm_apply g p q hq, hT, hT]

/-- Use a linear basis to transport a native PSC metric to a manifold
whose model is a space of real coordinate vectors. The new tangent
pairing is the old pairing applied to the images of the two vectors. -/
theorem exists_linearModel_positiveRiemannianMetric (g : NativeMetric E M) (e : V (I := I) ≃L[ℝ] E)
    (hPos : ∀ p q, q ∈ (chartAt E p).source →
      positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p e) (e.symm (chartAt E p q))) :
    letI := realLinearChartedSpace (M := M) e.symm
    letI := realLinearChartedSpace_isManifold (M := M) (n := ∞) e.symm
    ∃ G : NativeMetric (V (I := I)) M,
      (∀ q : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (V (I := I)) q q)) ∧
      ∀ (q : M) (v w : V (I := I)), G.inner q v w = g.inner q (e v) (e w) := by
  let := realLinearChartedSpace (M := M) e.symm
  let : IsManifold 𝓘(ℝ, V (I := I)) ∞ M := realLinearChartedSpace_isManifold (M := M) (n := ∞) e.symm
  let a (p : M) := chartAt E p
  let b (p : M) := chartAt (V (I := I)) p
  let U (p : M) := (a p).source
  let A (p : M) := riemannianMetricCoordinateMatrix g p e
  have hU (p : M) : U p ⊆ (b p).source := (realLinearModelChart_source e.symm (a p)).symm ▸ Set.Subset.rfl
  obtain ⟨G, hG⟩ := exists_riemannianMetric_of_positive_coordinate_atlas id U (fun p => (a p).open_source)
    (fun q => ⟨q, mem_chart_source E q⟩) hU A hPos
    (fun i j q hi hj => (riemannianMetricCoordinateMatrix_linearChartChange g e i j q hi hj).symm)
  refine ⟨G, fun q => (hG q q (mem_chart_source E q)).2, ?_⟩
  intro q v w
  have hqE : q ∈ (a q).source := mem_chart_source E q
  have hqV : q ∈ (b q).source := mem_chart_source (V (I := I)) q
  let x := b q q
  have hEq : riemannianPreferredChartMatrix G q x = A q x := (hG q q hqE).1.self_of_nhds
  have h := congrArg (fun B : Matrix I I ℝ => v ⬝ᵥ (B *ᵥ w)) hEq
  simp only [riemannianPreferredChartMatrix, A, riemannianMetricCoordinateMatrix_pair,
    ContinuousLinearEquiv.refl_apply] at h
  have hx : e x = a q q := e.apply_symm_apply _
  rw [show (b q).symm x = q from (b q).left_inv hqV, hx, (a q).left_inv hqE,
    tangentMetricChartForm_apply G q q hqV, tangentMetricChartForm_apply g q q hqE] at h
  have hV' : q ∈ (extChartAt 𝓘(ℝ, V (I := I)) q).source := by rwa [extChartAt_source]
  have hE' : q ∈ (extChartAt 𝓘(ℝ, E) q).source := by rwa [extChartAt_source]
  simpa only [tangentCoordChange_self hV', tangentCoordChange_self hE'] using h

end

end Uniruledness.AbelianCover
