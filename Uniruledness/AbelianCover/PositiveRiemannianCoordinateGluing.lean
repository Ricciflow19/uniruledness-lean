import Uniruledness.AbelianCover.RiemannianMetricFromCoordinates
import Uniruledness.AbelianCover.PositiveScalarCurvatureChartGluing

/-! Compatible PSC coordinate matrices assemble into a native metric. -/

namespace Uniruledness.AbelianCover

open Bundle ContinuousLinearMap Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 4500000

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (𝓘(ℝ, I → ℝ)) ∞ M]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev T (p : M) := TangentSpace (Model I) p
private abbrev Form := V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ

/-- The transition between two preferred charts in a real manifold. -/
def realCoordinateChartChange (p p' : M) : V (I := I) → V (I := I) :=
  (extChartAt (Model I) p') ∘ (extChartAt (Model I) p).symm

omit [DecidableEq I] in
theorem realCoordinateChartChange_fderiv (p p' q : M) (hq : q ∈ (chartAt (V (I := I)) p).source)
    (hq' : q ∈ (chartAt (V (I := I)) p').source) :
    HasFDerivAt (realCoordinateChartChange (I := I) p p') (tangentCoordChange (Model I) p p' q)
      (chartAt (V (I := I)) p q) := by
  have he : q ∈ (extChartAt (Model I) p).source ∩ (extChartAt (Model I) p').source := by
    simpa only [extChartAt_source] using show q ∈ (chartAt (V (I := I)) p).source ∩
      (chartAt (V (I := I)) p').source from ⟨hq, hq'⟩
  have h := hasFDerivWithinAt_tangentCoordChange (I := Model I) he
  rw [show Set.range (Model I) = univ by simp [Model, modelWithCornersSelf_coe, Set.range_id],
    hasFDerivWithinAt_univ] at h
  exact h

/-- Equality of metric matrices under pullback on an overlap is exactly
the compatibility needed for the two native tangent tensors. -/
theorem coordinateMetricTangentSection_eq_of_pullback
    (p p' q : M) (g g' : V (I := I) → Matrix I I ℝ)
    (hq : q ∈ (chartAt (V (I := I)) p).source) (hq' : q ∈ (chartAt (V (I := I)) p').source)
    (h : g (chartAt (V (I := I)) p q) =
      coordinateMetricPullback g' (realCoordinateChartChange p p') (chartAt (V (I := I)) p q)) :
    coordinateMetricTangentSection p g q = coordinateMetricTangentSection p' g' q := by
  let t := trivializationAt (V (I := I)) (T (I := I) (M := M)) p
  let t' := trivializationAt (V (I := I)) (T (I := I) (M := M)) p'
  let L := t.continuousLinearMapAt ℝ q
  let L' := t'.continuousLinearMapAt ℝ q
  let D := tangentCoordChange (Model I) p p' q
  let F := realCoordinateChartChange (I := I) p p'
  let x := chartAt (V (I := I)) p q
  have hFx : F x = chartAt (V (I := I)) p' q :=
    congrArg (chartAt (V (I := I)) p') ((chartAt (V (I := I)) p).left_inv hq)
  have hD : fderiv ℝ F x = D := (realCoordinateChartChange_fderiv p p' q hq hq').fderiv
  have hT (u : T (I := I) q) : D (L u) = L' u := by
    change D ((t.continuousLinearMapAt ℝ q) u) = (t'.continuousLinearMapAt ℝ q) u
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq']
    apply tangentCoordChange_comp
    rw [extChartAt_source, extChartAt_source, extChartAt_source]
    exact ⟨⟨mem_chart_source _ _, hq⟩, hq'⟩
  ext u w
  change coordinateMetricBilinearForm (g x) (L u) (L w) =
    coordinateMetricBilinearForm (g' (chartAt (V (I := I)) p' q)) (L' u) (L' w)
  rw [coordinateMetricBilinearForm_apply, coordinateMetricBilinearForm_apply, h,
    coordinateMetricPullback_pair g' F x (L u) (L w), hD, hFx, hT, hT]

/-- Reading a tangent tensor back in its defining coordinates recovers
the original matrix coefficients. -/
theorem riemannianMetricCoordinateMatrix_eq_of_tangentSection
    {n : ℕ∞ω} (G : ContMDiffRiemannianMetric (Model I) n (V (I := I)) (T (I := I) (M := M)))
    (p : M) (g : V (I := I) → Matrix I I ℝ) (x : V (I := I)) (hx : x ∈ (chartAt (V (I := I)) p).target)
    (h : G.inner ((chartAt (V (I := I)) p).symm x) =
      coordinateMetricTangentSection p g ((chartAt (V (I := I)) p).symm x)) :
    riemannianMetricCoordinateMatrix G p (ContinuousLinearEquiv.refl ℝ (V (I := I))) x = g x := by
  let q := (chartAt (V (I := I)) p).symm x
  have hq := (chartAt (V (I := I)) p).map_target hx
  have hForm : tangentMetricChartForm G p q = coordinateMetricBilinearForm (g x) := by
    unfold tangentMetricChartForm
    change (trivializationAt (Form (I := I)) (fun y : M => T (I := I) y →L[ℝ] T (I := I) y →L[ℝ] ℝ) p
      ⟨q, G.inner q⟩).2 = _
    rw [h, coordinateMetricTangentSection_chartForm p q g hq, (chartAt (V (I := I)) p).right_inv hx]
  ext i j
  rw [riemannianMetricCoordinateMatrix_apply]
  change tangentMetricChartForm G p q (Pi.single i 1) (Pi.single j 1) = _
  rw [hForm, coordinateMetricBilinearForm_single]

/-- An open cover with compatible smooth PSC coordinate matrices gives
a native smooth metric with positive scalar curvature in every chart
of the cover. -/
theorem exists_riemannianMetric_of_positive_coordinate_atlas {Λ : Type*}
    (p : Λ → M) (U : Λ → Set M) (hU : ∀ l, IsOpen (U l)) (hCover : ∀ q : M, ∃ l, q ∈ U l)
    (hChart : ∀ l, U l ⊆ (chartAt (V (I := I)) (p l)).source)
    (g : Λ → V (I := I) → Matrix I I ℝ)
    (hg : ∀ l q, q ∈ U l → positiveSmoothCoordinateMetricAt (g l) (chartAt (V (I := I)) (p l) q))
    (hEq : ∀ l k q, q ∈ U l → q ∈ U k → g l (chartAt (V (I := I)) (p l) q) =
      coordinateMetricPullback (g k) (realCoordinateChartChange (p l) (p k)) (chartAt (V (I := I)) (p l) q)) :
    ∃ G : ContMDiffRiemannianMetric (Model I) ∞ (V (I := I)) (T (I := I) (M := M)),
      ∀ l q, q ∈ U l →
        let x := chartAt (V (I := I)) (p l) q
        let G' := riemannianMetricCoordinateMatrix G (p l) (ContinuousLinearEquiv.refl ℝ (V (I := I)))
        G' =ᶠ[𝓝 x] g l ∧ positiveSmoothCoordinateMetricAt G' x := by
  letI : IsManifold (Model I) (∞ + 1) M := inferInstanceAs (IsManifold (Model I) ∞ M)
  let h (l : Λ) (q : M) := coordinateMetricTangentSection (p l) (g l) q
  have hPos (l : Λ) (q : M) (hq : q ∈ U l) :=
    coordinateMetricTangentSection_positive (p l) q (g l) (hChart l hq) (hg l q hq).1
  obtain ⟨G, hG⟩ := exists_contMDiffRiemannianMetric_of_openCover U hU hCover h
    (fun l k q hl hk => coordinateMetricTangentSection_eq_of_pullback (p l) (p k) q (g l) (g k)
      (hChart l hl) (hChart k hk) (hEq l k q hl hk))
    (fun l q hq => (hPos l q hq).1) (fun l q hq => (hPos l q hq).2.1) (fun l q hq => (hPos l q hq).2.2)
    (fun l q hq => coordinateMetricTangentSection_contMDiffAt (p l) q (g l) (hChart l hq) (hg l q hq).2.1)
  refine ⟨G, ?_⟩
  intro l q hq
  let e := chartAt (V (I := I)) (p l)
  let x := e q
  have hx : x ∈ e.target := e.map_source (hChart l hq)
  have hInv : e.symm x = q := e.left_inv (hChart l hq)
  have hC : ContinuousAt e.symm x := (e.continuousOn_symm x hx).continuousAt (e.open_target.mem_nhds hx)
  have hNear := hC.eventually (show ∀ᶠ y in 𝓝 (e.symm x), y ∈ U l from hInv.symm ▸ (hU l).eventually_mem hq)
  have hGerm : riemannianMetricCoordinateMatrix G (p l) (ContinuousLinearEquiv.refl ℝ (V (I := I))) =ᶠ[𝓝 x] g l := by
    filter_upwards [e.open_target.eventually_mem hx, hNear] with y hy hUy
    exact riemannianMetricCoordinateMatrix_eq_of_tangentSection G (p l) (g l) y hy (hG l (e.symm y) hUy)
  exact ⟨hGerm, (positiveSmoothCoordinateMetricAt_congr hGerm).mpr (hg l q hq)⟩

end

end Uniruledness.AbelianCover
