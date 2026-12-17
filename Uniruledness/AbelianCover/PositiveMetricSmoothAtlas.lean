import Uniruledness.AbelianCover.PositiveRiemannianCoordinateGluing
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility
import Uniruledness.AbelianCover.CoordinatePullbackComposition
import Uniruledness.AbelianCover.SmoothChartTangentMetric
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

omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem smoothChart_pullback_reverse
    (e f : OpenPartialHomeomorph M (V (I := I)))
    (he : ContMDiffOn (Model I) (Model I) ∞ e e.source)
    (hei : ContMDiffOn (Model I) (Model I) ∞ e.symm e.target)
    (hf : ContMDiffOn (Model I) (Model I) ∞ f f.source)
    (hfi : ContMDiffOn (Model I) (Model I) ∞ f.symm f.target)
    (q : M) (hqe : q ∈ e.source) (hqf : q ∈ f.source)
    (g h : V (I := I) → Matrix I I ℝ)
    (hEq : g (e q) = coordinateMetricPullback h (f ∘ e.symm) (e q)) :
    h (f q) = coordinateMetricPullback g (e ∘ f.symm) (f q) := by
  let S := e ∘ f.symm
  let T := f ∘ e.symm
  have hS : S (f q) = e q := congrArg e (f.left_inv hqf)
  have hDS : DifferentiableAt ℝ S (f q) :=
    (contMDiffAt_iff_contDiffAt.mp (realOpenChart_transition_localDiffeomorph f e hf hfi he hei
      q hqf hqe).contMDiffAt).differentiableAt (by simp)
  have hDT : DifferentiableAt ℝ T (S (f q)) := by
    rw [hS]
    exact (contMDiffAt_iff_contDiffAt.mp (realOpenChart_transition_localDiffeomorph e f he hei hf hfi
      q hqe hqf).contMDiffAt).differentiableAt (by simp)
  have hGerm : T ∘ S =ᶠ[𝓝 (f q)] id := by
    have ht : f q ∈ f.target := f.map_source hqf
    have hNear : ∀ᶠ y in 𝓝 (f q), f.symm y ∈ e.source := (f.symm.continuousAt ht).eventually (by
      rw [f.left_inv hqf]
      exact e.open_source.eventually_mem hqe)
    filter_upwards [f.open_target.eventually_mem ht, hNear] with y hy hy'
    change f (e.symm (e (f.symm y))) = y
    rw [e.left_inv hy', f.right_inv hy]
  calc
    h (f q) = coordinateMetricPullback h id (f q) := (congrFun (coordinateMetricPullback_id h) (f q)).symm
    _ = coordinateMetricPullback h (T ∘ S) (f q) := by
      simp only [coordinateMetricPullback, coordinateJacobianMatrix, hGerm.fderiv_eq, hGerm.self_of_nhds]
    _ = coordinateMetricPullback (coordinateMetricPullback h T) S (f q) :=
      coordinateMetricPullback_comp h T S (f q) hDT hDS
    _ = coordinateMetricPullback g S (f q) := by
      unfold coordinateMetricPullback
      change _ * coordinateMetricPullback h T (S (f q)) * _ = _ * g (S (f q)) * _
      rw [hS, ← hEq]

set_option maxHeartbeats 2400000 in
/-- Extend PSC coefficients from auxiliary charts by an existing native
metric on a complementary open set. Only the pullback from the native
metric to the auxiliary chart is needed on their overlap. -/
theorem exists_riemannianMetric_replacement {Λ : Type*}
    (G : Metric (I := I) (M := M)) (W : Set M) (hW : IsOpen W)
    (hG : ∀ q ∈ W, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (V (I := I)) q q))
    (c : Λ → OpenPartialHomeomorph M (V (I := I))) (U : Λ → Set M)
    (hU : ∀ i, IsOpen (U i)) (hSub : ∀ i, U i ⊆ (c i).source)
    (hCover : ∀ q : M, q ∈ W ∨ ∃ i, q ∈ U i)
    (hc : ∀ i, ContMDiffOn (Model I) (Model I) ∞ (c i) (c i).source)
    (hci : ∀ i, ContMDiffOn (Model I) (Model I) ∞ (c i).symm (c i).target)
    (g : Λ → V (I := I) → Matrix I I ℝ)
    (hg : ∀ i q, q ∈ U i → positiveSmoothCoordinateMetricAt (g i) (c i q))
    (hEq : ∀ i j q, q ∈ U i → q ∈ U j →
      g i (c i q) = coordinateMetricPullback (g j) (c j ∘ (c i).symm) (c i q))
    (hOld : ∀ i p q, q ∈ U i → q ∈ W → q ∈ (chartAt (V (I := I)) p).source →
      g i (c i q) = coordinateMetricPullback (riemannianPreferredChartMatrix G p)
        (chartAt (V (I := I)) p ∘ (c i).symm) (c i q)) :
    ∃ G' : Metric (I := I) (M := M),
      (∀ q : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G' q) (chartAt (V (I := I)) q q)) ∧
      (∀ q ∈ W, ∀ u w : V (I := I), G'.inner q u w = G.inner q u w) ∧
      ∀ i q, q ∈ U i → ∀ u w : V (I := I),
        let L := mfderiv (Model I) (Model I) (c i) q
        G'.inner q u w = (L u) ⬝ᵥ (g i (c i q) *ᵥ L w) := by
  let C : Λ ⊕ M → OpenPartialHomeomorph M (V (I := I)) := Sum.elim c (chartAt (V (I := I)))
  let A : Λ ⊕ M → Set M := Sum.elim U (fun p => W ∩ (chartAt (V (I := I)) p).source)
  let B : Λ ⊕ M → V (I := I) → Matrix I I ℝ := Sum.elim g (riemannianPreferredChartMatrix G)
  have hAS (i : Λ ⊕ M) : A i ⊆ (C i).source := by
    cases i with
    | inl i => exact hSub i
    | inr p => exact inter_subset_right
  have hAC : ∀ q : M, ∃ i, q ∈ A i := fun q => by
    rcases hCover q with hq | ⟨i, hi⟩
    · exact ⟨.inr q, hq, mem_chart_source _ _⟩
    · exact ⟨.inl i, hi⟩
  have hA (i : Λ ⊕ M) : IsOpen (A i) := by
    cases i with
    | inl i => exact hU i
    | inr p => exact hW.inter (chartAt (V (I := I)) p).open_source
  have hC (i : Λ ⊕ M) : ContMDiffOn (Model I) (Model I) ∞ (C i) (C i).source := by
    cases i with
    | inl i => exact hc i
    | inr p => exact contMDiffOn_chart
  have hCi (i : Λ ⊕ M) : ContMDiffOn (Model I) (Model I) ∞ (C i).symm (C i).target := by
    cases i with
    | inl i => exact hci i
    | inr p => exact contMDiffOn_chart_symm
  have hB (i : Λ ⊕ M) (q : M) (hq : q ∈ A i) : positiveSmoothCoordinateMetricAt (B i) (C i q) := by
    cases i with
    | inl i => exact hg i q hq
    | inr p =>
      apply riemannianMetricCoordinateMatrix_positive_chart_independent G q p q (mem_chart_source _ _) hq.2
      exact hG q hq.1
  have hCompat (i j : Λ ⊕ M) (q : M) (hi : q ∈ A i) (hj : q ∈ A j) :
      B i (C i q) = coordinateMetricPullback (B j) (C j ∘ (C i).symm) (C i q) := by
    rcases i with i | p <;> rcases j with j | p'
    · exact hEq i j q hi hj
    · exact hOld i p' q hi hj.1 hj.2
    · exact smoothChart_pullback_reverse (c j) (chartAt (V (I := I)) p) (hc j) (hci j)
        (contMDiffOn_chart (I := Model I) (x := p)) (contMDiffOn_chart_symm (I := Model I) (x := p))
        q (hSub j hj) hi.2 (g j) (riemannianPreferredChartMatrix G p) (hOld j p q hj hi.1 hi.2)
    · exact (riemannianMetricCoordinateMatrix_chartChange G p p' q hi.2 hj.2).symm
  obtain ⟨G', hPSC, hMatch⟩ := exists_riemannianMetric_of_positive_smoothCharts C A hA hAC hAS hC hCi B hB hCompat
  refine ⟨G', hPSC, ?_, ?_⟩
  · intro q hq u w
    let d := chartAt (V (I := I)) q
    have hqD : q ∈ d.source := mem_chart_source _ _
    have h := (hMatch (.inr q) q q ⟨hq, hqD⟩ hqD).self_of_nhds
    change riemannianPreferredChartMatrix G' q (d q) =
      coordinateMetricPullback (riemannianPreferredChartMatrix G q) (d ∘ d.symm) (d q) at h
    have hId : (d ∘ d.symm : V (I := I) → V (I := I)) =ᶠ[𝓝 (d q)] id :=
      (d.open_target.eventually_mem (d.map_source hqD)).mono fun x hx => d.right_inv hx
    have hA' : coordinateMetricPullback (riemannianPreferredChartMatrix G q) (d ∘ d.symm) (d q) =
        riemannianPreferredChartMatrix G q (d q) := by
      calc
        _ = coordinateMetricPullback (riemannianPreferredChartMatrix G q) id (d q) := by
          simp only [coordinateMetricPullback, coordinateJacobianMatrix, hId.fderiv_eq, hId.self_of_nhds]
        _ = _ := congrFun (coordinateMetricPullback_id (riemannianPreferredChartMatrix G q)) (d q)
    have h₀ := riemannian_inner_eq_smoothChart_pair G' d q hqD (contMDiffOn_chart (I := Model I))
      (riemannianPreferredChartMatrix G q) h u w
    have h₁ := riemannian_inner_eq_smoothChart_pair G d q hqD (contMDiffOn_chart (I := Model I))
      (riemannianPreferredChartMatrix G q) hA'.symm u w
    exact h₀.trans h₁.symm
  · intro i q hq u w
    exact riemannian_inner_eq_smoothChart_pair G' (c i) q (hSub i hq) (hc i) (g i)
      (hMatch (.inl i) q q hq (mem_chart_source _ _)).self_of_nhds u w

end

end Uniruledness.AbelianCover
