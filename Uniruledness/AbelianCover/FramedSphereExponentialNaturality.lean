import Uniruledness.AbelianCover.FramedSphereNormalEmbedding
import Uniruledness.AbelianCover.CoordinateExponentialNaturality
import Uniruledness.AbelianCover.NativeCoordinateMetricCompatibility
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Ambient chart independence of the native framed normal exponential. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type u) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

omit [DecidableEq I] in
private def preferredRealPartialDiffeomorph (a : M) : PartialDiffeomorph (Model I) (Model I) M (I → ℝ) ∞ :=
  { toPartialEquiv := (chartAt (I → ℝ) a).toPartialEquiv
    open_source := (chartAt (I → ℝ) a).open_source
    open_target := (chartAt (I → ℝ) a).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }

omit [DecidableEq I] in
/-- Chart changes between preferred charts are smooth with invertible
derivatives everywhere in the open overlap. -/
theorem realPreferredChartTransition_isLocalDiffeomorphAt (a a' : M) (x : I → ℝ)
    (hx : x ∈ (chartAt (I → ℝ) a).target)
    (hx' : (chartAt (I → ℝ) a).symm x ∈ (chartAt (I → ℝ) a').source) :
    IsLocalDiffeomorphAt (Model I) (Model I) ∞ (chartAt (I → ℝ) a' ∘ (chartAt (I → ℝ) a).symm) x :=
  ((preferredRealPartialDiffeomorph a).symm.isLocalDiffeomorphAt _ _ _ hx).comp _ _
    ((preferredRealPartialDiffeomorph a').isLocalDiffeomorphAt _ _ _ hx')

set_option maxHeartbeats 1600000 in
omit [DecidableEq I] in
/-- Ambient chart changes transport both the position and the initial
normal velocity through the geodesic phase coordinate map. -/
theorem FramedSphereNormalEmbedding.phase_change {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a a' : M) (w : Sphere E × V)
    (ha : S.embedding w.1 ∈ (chartAt (I → ℝ) a).source)
    (ha' : S.embedding w.1 ∈ (chartAt (I → ℝ) a').source) :
    S.phase a' w = coordinateGeodesicPhaseMap (chartAt (I → ℝ) a' ∘ (chartAt (I → ℝ) a).symm) (S.phase a w) := by
  let c := chartAt (I → ℝ) a
  let c' := chartAt (I → ℝ) a'
  let x := S.embedding w.1
  let z := c x
  let f := c' ∘ c.symm
  have hGerm : c' =ᶠ[𝓝 x] f ∘ c := (c.open_source.eventually_mem ha).mono fun y hy =>
    (congrArg c' (c.left_inv hy)).symm
  have hx : c.symm z ∈ c'.source := (c.left_inv ha).symm ▸ ha'
  have hz : z ∈ c.target := c.map_source ha
  have hf := (realPreferredChartTransition_isLocalDiffeomorphAt a a' z hz hx).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (Model I) (Model I) c x := mdifferentiableAt_atlas (chart_mem_atlas _ _) ha
  let A : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model I) (Model I) c x
  let A' : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model I) (Model I) c' x
  have hD : A' = (fderiv ℝ f z).comp A := hGerm.mfderiv_eq.trans ((mfderiv_comp x hf hc).trans
    (congrArg (fun L : (I → ℝ) →L[ℝ] (I → ℝ) => L.comp A) (mfderiv_eq_fderiv (f := f) (x := z))))
  change (c' x, A' (S.normal w.1 w.2)) = (f z, fderiv ℝ f z (A (S.normal w.1 w.2)))
  exact Prod.ext (congrArg c' (c.left_inv ha)).symm (congrArg (fun L : (I → ℝ) →L[ℝ] (I → ℝ) => L (S.normal w.1 w.2)) hD)

omit [DecidableEq I] in
/-- The normal phase depends continuously on both the base and vector
in any ambient chart containing the base point. -/
theorem FramedSphereNormalEmbedding.phase_continuousAt {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a : M) (p : Sphere E) (v : V)
    (ha : S.embedding p ∈ (chartAt (I → ℝ) a).source) : ContinuousAt (S.phase a) (p, v) := by
  let c := chartAt (I → ℝ) a
  let B := surgeryCylinderSphereChart (k := m) p
  let ν := framedSphereNormalCoordinateFrame (m := m) (I := I) S.embedding S.normal a p
  let Q (w : Sphere E × V) := (c (S.embedding w.1), ν (B w.1) w.2)
  have hp : p ∈ B.source := by
    simpa only [B, surgeryCylinderSphereChart, realLinearModelChart_source] using mem_chart_source (EuclideanSpace ℝ (Fin m)) p
  have hν : ContinuousAt ν (B p) := (S.normal_smooth a p (B p) (B.map_source hp) ((B.left_inv hp).symm ▸ ha)).continuousAt
  have hBase : ContinuousAt (c ∘ S.embedding : Sphere E → I → ℝ) p :=
    (c.continuousAt ha).comp (S.smooth p).continuousAt
  have hνB : ContinuousAt (ν ∘ B : Sphere E → V →L[ℝ] (I → ℝ)) p := hν.comp (B.continuousAt hp)
  have hQ : ContinuousAt Q (p, v) := by
    have hFst : ContinuousAt (Prod.fst : Sphere E × V → Sphere E) (p, v) := continuousAt_fst
    have hSnd : ContinuousAt (Prod.snd : Sphere E × V → V) (p, v) := continuousAt_snd
    exact (hBase.comp hFst).prodMk ((hνB.comp hFst).clm_apply hSnd)
  have hNear : ∀ᶠ w : Sphere E × V in 𝓝 (p, v), w.1 ∈ B.source :=
    continuousAt_fst.eventually (B.open_source.eventually_mem hp)
  refine hQ.congr_of_eventuallyEq (hNear.mono fun w hw => ?_)
  change _ = (c (S.embedding w.1),
    mfderiv (Model I) (Model I) c (S.embedding (B.symm (B w.1))) (S.normal (B.symm (B w.1)) w.2))
  rw [B.left_inv hw]
  rfl

/-- Trajectory control gives continuity at zero velocity and identifies
the endpoint there without a separate smoothness hypothesis on the endpoint map. -/
theorem coordinateGeodesicEndpointsStayNear_tendsto
    (g : (I → ℝ) → Matrix I I ℝ) (X : (I → ℝ) × (I → ℝ) → I → ℝ) (x : I → ℝ)
    (hX : coordinateGeodesicEndpointsStayNear g X x 1) : Tendsto X (𝓝 (x, 0)) (𝓝 x) := by
  refine tendsto_def.mpr fun U hU => ?_
  have hN : Prod.fst ⁻¹' U ∈ 𝓝 (x, (0 : I → ℝ)) := continuousAt_fst.preimage_mem_nhds hU
  filter_upwards [hX (Prod.fst ⁻¹' U) hN] with w ⟨α, _, hEnd, hInside⟩
  change X w ∈ U
  rw [← hEnd]
  exact (hInside 1 ⟨zero_le_one, le_rfl⟩).2

set_option maxHeartbeats 2600000 in
/-- Local normal endpoint constructions in two ambient charts agree
as native maps near the common zero-section point. -/
theorem FramedSphereNormalEmbedding.normalEndpoint_overlap {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a a' : M) (p : Sphere E)
    (X X' : (I → ℝ) × (I → ℝ) → I → ℝ)
    (ha : S.embedding p ∈ (chartAt (I → ℝ) a).source)
    (ha' : S.embedding p ∈ (chartAt (I → ℝ) a').source)
    (hX : coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a) X
      (chartAt (I → ℝ) a (S.embedding p)) 1)
    (hX' : coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a') X'
      (chartAt (I → ℝ) a' (S.embedding p)) 1) :
    (chartAt (I → ℝ) a).symm ∘ X ∘ S.phase a =ᶠ[𝓝 (p, (0 : V))]
      (chartAt (I → ℝ) a').symm ∘ X' ∘ S.phase a' := by
  let c := chartAt (I → ℝ) a
  let c' := chartAt (I → ℝ) a'
  let x := S.embedding p
  let z := c x
  let f := c' ∘ c.symm
  let g := riemannianPreferredChartMatrix G a
  let g' := riemannianPreferredChartMatrix G a'
  have hLeft : c.symm z = x := c.left_inv ha
  have hF : f z = c' x := congrArg c' hLeft
  have hz : z ∈ c.target := c.map_source ha
  have hz' : f z ∈ c'.target := hF.symm ▸ c'.map_source ha'
  have hNear : ∀ᶠ w in 𝓝 z, c.symm w ∈ c'.source :=
    (c.symm.continuousAt hz).eventually (hLeft.symm ▸ c'.open_source.eventually_mem ha')
  have hf : ∀ᶠ w in 𝓝 z, (∃ L : (I → ℝ) ≃L[ℝ] (I → ℝ), HasFDerivAt f (L : (I → ℝ) →L[ℝ] (I → ℝ)) w) ∧
      ContDiffAt ℝ 2 f w := by
    filter_upwards [c.open_target.eventually_mem hz, hNear] with w hw hw'
    have h := realPreferredChartTransition_isLocalDiffeomorphAt a a' w hw hw'
    let L : (I → ℝ) ≃L[ℝ] (I → ℝ) := h.mfderivToContinuousLinearEquiv (by simp)
    have hDiff := contMDiffAt_iff_contDiffAt.mp h.contMDiffAt
    refine ⟨⟨L, ?_⟩, hDiff.of_le (by simp)⟩
    have hL : (L : (I → ℝ) →L[ℝ] (I → ℝ)) = mfderiv (Model I) (Model I) f w :=
      h.mfderivToContinuousLinearEquiv_coe (by simp)
    rw [hL, mfderiv_eq_fderiv]
    exact (hDiff.differentiableAt (by simp)).hasFDerivAt
  have hg : g =ᶠ[𝓝 z] coordinateMetricPullback g' f :=
    (riemannianMetricCoordinateMatrix_chartChange_germ G a a' x ha ha').symm
  let : IsManifold (Model I) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model I) ∞ M)
  have hg' : ∀ᶠ w in 𝓝 (f z), (∀ i j, ContDiffAt ℝ 2 (fun v => g' v i j) w) ∧ (g' w).PosDef :=
    (c'.open_target.eventually_mem hz').mono fun w hw =>
      ⟨fun i j => (riemannianMetricCoordinateMatrix_contDiffAt G a' (ContinuousLinearEquiv.refl ℝ (I → ℝ)) w hw i j).of_le (by simp),
        riemannianMetricCoordinateMatrix_posDef G a' (ContinuousLinearEquiv.refl ℝ (I → ℝ)) w hw⟩
  have hQ₀ : S.phase a (p, 0) = (z, 0) := S.phase_zero a p
  have hTQ : Tendsto (S.phase a) (𝓝 (p, (0 : V))) (𝓝 (z, 0)) := hQ₀ ▸ (S.phase_continuousAt a p 0 ha).tendsto
  have hT₀ : Tendsto X (𝓝 (z, (0 : I → ℝ))) (𝓝 z) := coordinateGeodesicEndpointsStayNear_tendsto g X z hX
  have hChart : c.symm =ᶠ[𝓝 z] c'.symm ∘ f := hNear.mono fun w hw => (c'.left_inv hw).symm
  have hEmb : ContinuousAt (S.embedding ∘ Prod.fst : Sphere E × V → M) (p, 0) :=
    (S.smooth p).continuousAt.comp continuousAt_fst
  have hPhase : S.phase a' =ᶠ[𝓝 (p, (0 : V))] coordinateGeodesicPhaseMap f ∘ S.phase a := by
    filter_upwards [hEmb.eventually (c.open_source.eventually_mem ha), hEmb.eventually (c'.open_source.eventually_mem ha')] with w hw hw'
    exact S.phase_change a a' w hw hw'
  exact coordinateNormalEndpoint_eventuallyEq_change_coordinates g g' f X X' z (S.phase a) (S.phase a')
    (p, 0) c.symm c'.symm hTQ hPhase hChart hT₀ hX (hF.symm ▸ hX') hf hg hg'

end

end Uniruledness.AbelianCover
