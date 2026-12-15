import Uniruledness.AbelianCover.PositiveRiemannianCoordinateGluing
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility
import Uniruledness.AbelianCover.CoordinatePullbackComposition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Construct a native PSC metric from smooth charts chosen for a geometric construction. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev Metric := ContMDiffRiemannianMetric (Model I) ∞ (V (I := I))
  (TangentSpace (M := M) (Model I))

omit [DecidableEq I] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem realOpenChart_isLocalDiffeomorph
    (e : OpenPartialHomeomorph M (V (I := I)))
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (he' : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target) :
    ∃ Φ : PartialDiffeomorph (Model I) (Model I) M (V (I := I)) ∞, Φ.toOpenPartialHomeomorph = e :=
  ⟨{ toPartialEquiv := e.toPartialEquiv
     open_source := e.open_source
     open_target := e.open_target
     contMDiffOn_toFun := he
     contMDiffOn_invFun := he' }, rfl⟩

omit [DecidableEq I] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem realOpenChart_transition_localDiffeomorph
    (e f : OpenPartialHomeomorph M (V (I := I)))
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (he' : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target)
    (hf : ContMDiffOn (Model I) (Model I) ∞ f f.source)
    (hf' : ContMDiffOn (Model I) (Model I) ∞ f.symm f.target)
    (q : M) (hq : q ∈ e.source) (hq' : q ∈ f.source) :
    IsLocalDiffeomorphAt (Model I) (Model I) ∞ (f ∘ e.symm) (e q) := by
  obtain ⟨E, hE⟩ := realOpenChart_isLocalDiffeomorph e he he'
  obtain ⟨F, hF⟩ := realOpenChart_isLocalDiffeomorph f hf hf'
  have hEt : e q ∈ E.symm.source := by
    change e q ∈ E.toOpenPartialHomeomorph.target
    rw [hE]
    exact e.map_source hq
  have hFs : q ∈ F.source := by
    change q ∈ F.toOpenPartialHomeomorph.source
    rwa [hF]
  have hRight : (e.symm : V (I := I) → M) = (E.symm : V (I := I) → M) :=
    congrArg (fun g : OpenPartialHomeomorph M (V (I := I)) =>
    (g.symm : V (I := I) → M)) hE.symm
  have hFwd : (f : M → V (I := I)) = F := congrArg
    (fun g : OpenPartialHomeomorph M (V (I := I)) => (g : M → V (I := I))) hF.symm
  have hEq : E.symm (e q) = q := by rw [← hRight, e.left_inv hq]
  rw [hRight, hFwd]
  exact (E.symm.isLocalDiffeomorphAt _ _ _ hEt).comp (Model I) (V (I := I))
    (hEq.symm ▸ F.isLocalDiffeomorphAt _ _ _ hFs)

set_option maxHeartbeats 2800000 in
/-- Positive smooth coordinate metrics in any smooth open charts glue to
a native PSC metric when their transition maps pull back the coefficients
exactly. The resulting coefficients agree as germs in preferred charts. -/
theorem exists_riemannianMetric_of_positive_smoothCharts {Λ : Type*}
    (c : Λ → OpenPartialHomeomorph M (V (I := I))) (U : Λ → Set M)
    (hU : ∀ i, IsOpen (U i)) (hCover : ∀ q : M, ∃ i, q ∈ U i) (hSub : ∀ i, U i ⊆ (c i).source)
    (hc : ∀ i, ContMDiffOn (Model I) (Model I) ∞ (c i) (c i).source)
    (hc' : ∀ i, ContMDiffOn (Model I) (Model I) ∞ (c i).symm (c i).target)
    (g : Λ → V (I := I) → Matrix I I ℝ)
    (hG : ∀ i q, q ∈ U i → positiveSmoothCoordinateMetricAt (g i) (c i q))
    (hEq : ∀ i j q, q ∈ U i → q ∈ U j →
      g i (c i q) = coordinateMetricPullback (g j) (c j ∘ (c i).symm) (c i q)) :
    ∃ G : Metric (I := I) (M := M),
      (∀ q : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (V (I := I)) q q)) ∧
      ∀ i p q, q ∈ U i → q ∈ (chartAt (V (I := I)) p).source →
        riemannianPreferredChartMatrix G p =ᶠ[𝓝 (chartAt (V (I := I)) p q)]
          coordinateMetricPullback (g i) (c i ∘ (chartAt (V (I := I)) p).symm) := by
  let a (p : M) := chartAt (V (I := I)) p
  let O (i : Λ × M) := U i.1 ∩ (a i.2).source
  let F (i : Λ × M) : V (I := I) → V (I := I) := c i.1 ∘ (a i.2).symm
  let A (i : Λ × M) := coordinateMetricPullback (g i.1) (F i)
  have hO (i : Λ × M) : IsOpen (O i) := (hU i.1).inter (a i.2).open_source
  have hFLoc (i : Λ × M) (q : M) (hq : q ∈ O i) :
      IsLocalDiffeomorphAt (Model I) (Model I) ∞ (F i) (a i.2 q) :=
    realOpenChart_transition_localDiffeomorph (a i.2) (c i.1)
      (contMDiffOn_chart (I := Model I) (x := i.2)) (contMDiffOn_chart_symm (I := Model I) (x := i.2))
      (hc i.1) (hc' i.1) q hq.2 (hSub i.1 hq.1)
  have hPos (i : Λ × M) (q : M) (hq : q ∈ O i) :
      positiveSmoothCoordinateMetricAt (A i) (a i.2 q) := by
    let x := a i.2 q
    let hLoc := hFLoc i q hq
    let L : V (I := I) ≃L[ℝ] V (I := I) := hLoc.mfderivToContinuousLinearEquiv (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have hf : ContDiffAt ℝ ∞ (F i) x := contMDiffAt_iff_contDiffAt.mp hLoc.contMDiffAt
    have hd : HasFDerivAt (F i) (L : V (I := I) →L[ℝ] V (I := I)) x := by
      have hL : (L : V (I := I) →L[ℝ] V (I := I)) = mfderiv (Model I) (Model I) (F i) x :=
        hLoc.mfderivToContinuousLinearEquiv_coe (by simp)
      rw [hL, mfderiv_eq_fderiv]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    have hx : F i x = c i.1 q := by
      change c i.1 ((a i.2).symm (a i.2 q)) = _
      rw [(a i.2).left_inv hq.2]
    have hMetric : positiveSmoothCoordinateMetricAt (g i.1) (F i x) := hx.symm ▸ hG i.1 q hq.1
    have hVals : ∀ᶠ y in 𝓝 (c i.1 q), y ∈ (c i.1).target ∧ (c i.1).symm y ∈ U i.1 := by
      have hqT := (c i.1).map_source (hSub i.1 hq.1)
      have hC := (c i.1).symm.continuousAt hqT
      exact ((c i.1).open_target.eventually_mem hqT).and
        (hC.eventually (by rw [(c i.1).left_inv (hSub i.1 hq.1)]; exact (hU i.1).eventually_mem hq.1))
    have hSymm : ∀ᶠ y in 𝓝 (F i x), ∀ j k, g i.1 y j k = g i.1 y k j := by
      rw [hx]
      filter_upwards [hVals] with y ⟨hy, hyU⟩ j k
      have hyPD := (hG i.1 ((c i.1).symm y) hyU).1
      rw [(c i.1).right_inv hy] at hyPD
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hyPD.isHermitian.eq k) j
    exact positiveSmoothCoordinateMetricAt_pullback (g i.1) (F i) x L hd hf hMetric hSymm
  have hCompat (i j : Λ × M) (q : M) (hi : q ∈ O i) (hj : q ∈ O j) :
      A i (a i.2 q) = coordinateMetricPullback (A j) (realCoordinateChartChange i.2 j.2) (a i.2 q) := by
    let x := a i.2 q
    let T := realCoordinateChartChange (I := I) i.2 j.2
    let S := c j.1 ∘ (c i.1).symm
    have hFi : DifferentiableAt ℝ (F i) x :=
      (contMDiffAt_iff_contDiffAt.mp (hFLoc i q hi).contMDiffAt).differentiableAt (by simp)
    have hFiVal : F i x = c i.1 q := congrArg (c i.1) ((a i.2).left_inv hi.2)
    have hTVal : T x = a j.2 q := congrArg (a j.2) ((a i.2).left_inv hi.2)
    have hSd : DifferentiableAt ℝ S (F i x) := by
      rw [hFiVal]
      have hSLoc := realOpenChart_transition_localDiffeomorph
        (c i.1) (c j.1) (hc i.1) (hc' i.1) (hc j.1) (hc' j.1) q (hSub i.1 hi.1) (hSub j.1 hj.1)
      exact (contMDiffAt_iff_contDiffAt.mp hSLoc.contMDiffAt).differentiableAt (by simp)
    have hTd : DifferentiableAt ℝ T x := (realCoordinateChartChange_fderiv i.2 j.2 q hi.2 hj.2).differentiableAt
    have hFj : DifferentiableAt ℝ (F j) (T x) := by
      rw [hTVal]
      exact (contMDiffAt_iff_contDiffAt.mp (hFLoc j q hj).contMDiffAt).differentiableAt (by simp)
    have hGerm : S ∘ F i =ᶠ[𝓝 x] F j ∘ T := by
      have hd : x ∈ (a i.2).target := (a i.2).map_source hi.2
      have hC := (a i.2).symm.continuousAt hd
      have hNear : ∀ᶠ y in 𝓝 x, (a i.2).symm y ∈ U i.1 ∩ (a j.2).source :=
        hC.eventually (by
          rw [(a i.2).left_inv hi.2]
          exact ((hU i.1).inter (a j.2).open_source).eventually_mem ⟨hi.1, hj.2⟩)
      filter_upwards [hNear] with y hy
      change c j.1 ((c i.1).symm (c i.1 ((a i.2).symm y))) =
        c j.1 ((a j.2).symm (a j.2 ((a i.2).symm y)))
      rw [(c i.1).left_inv (hSub i.1 hy.1), (a j.2).left_inv hy.2]
    have hValue : g i.1 (F i x) = coordinateMetricPullback (g j.1) S (F i x) := by
      rw [hFiVal]
      exact hEq i.1 j.1 q hi.1 hj.1
    calc
      A i x = coordinateMetricPullback (coordinateMetricPullback (g j.1) S) (F i) x := by
        unfold A coordinateMetricPullback
        change _ * g i.1 (F i x) * _ = _ * coordinateMetricPullback (g j.1) S (F i x) * _
        rw [hValue]
      _ = coordinateMetricPullback (g j.1) (S ∘ F i) x :=
        (coordinateMetricPullback_comp (g j.1) S (F i) x hSd hFi).symm
      _ = coordinateMetricPullback (g j.1) (F j ∘ T) x := by
        simp only [coordinateMetricPullback, coordinateJacobianMatrix, hGerm.fderiv_eq, hGerm.self_of_nhds]
      _ = coordinateMetricPullback (A j) T x := coordinateMetricPullback_comp (g j.1) (F j) T x hFj hTd
  obtain ⟨G, hFound⟩ := exists_riemannianMetric_of_positive_coordinate_atlas Prod.snd O hO
    (fun q => by obtain ⟨i, hi⟩ := hCover q; exact ⟨(i, q), hi, mem_chart_source _ _⟩)
    (fun _ => inter_subset_right) A hPos hCompat
  refine ⟨G, ?_, fun i p q hq hqp => (hFound (i, p) q ⟨hq, hqp⟩).1⟩
  intro q
  obtain ⟨i, hi⟩ := hCover q
  exact (hFound (i, q) q ⟨hi, mem_chart_source _ _⟩).2

end

end Uniruledness.AbelianCover
