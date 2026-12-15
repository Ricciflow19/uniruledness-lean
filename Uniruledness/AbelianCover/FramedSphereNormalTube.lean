import Uniruledness.AbelianCover.FramedSphereLocalExponential
import Uniruledness.AbelianCover.FramedSphereExponentialNaturality
import Uniruledness.AbelianCover.CompactChartCoordinateCover
import Uniruledness.AbelianCover.CompactNormalTube

/-! The native normal exponential tube of a compact framed sphere. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type u) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

set_option maxHeartbeats 2400000 in
/-- A vertical slice of the normal exponential has the prescribed
normal framing as its derivative at the zero section. -/
theorem FramedSphereNormalEmbedding.normal_mfderiv_of_normalEndpoint {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (y : Sphere E)
    (T : V → M) (hZero : T 0 = S.embedding y) (hT : MDifferentiableAt (𝓘(ℝ, V)) (Model I) T 0)
    (X : (I → ℝ) × (I → ℝ) → I → ℝ) :
    let c := chartAt (I → ℝ) (S.embedding y)
    HasFDerivAt X (ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
        ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)) (c (S.embedding y), 0) →
    (c ∘ T) =ᶠ[𝓝 (0 : V)] (fun v => X (S.phase (S.embedding y) (y, v))) →
    (mfderiv (𝓘(ℝ, V)) (Model I) T 0 : V →L[ℝ] (I → ℝ)) = S.normal y := by
  intro c hDX hEq
  let a := S.embedding y
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model I) (Model I) c a
  let N : V →L[ℝ] (I → ℝ) := S.normal y
  let Z : V →L[ℝ] (I → ℝ) := L.comp N
  let P (v : V) := (c a, Z v)
  let A := ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) + ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)
  have hP : HasFDerivAt P ((0 : V →L[ℝ] (I → ℝ)).prod Z) 0 :=
    (hasFDerivAt_const (c a) (0 : V)).prodMk Z.hasFDerivAt
  have hP₀ : P 0 = (c a, 0) := by change (c a, Z 0) = _; rw [map_zero]
  have hX : HasFDerivAt X A (P 0) := hP₀.symm ▸ hDX
  have hAZ : A.comp ((0 : V →L[ℝ] (I → ℝ)).prod Z) = Z := by
    ext v i
    simp [A]
  have hTZ : fderiv ℝ (c ∘ T) 0 = Z := by
    have h := hX.comp 0 hP
    rw [hAZ] at h
    exact (h.congr_of_eventuallyEq hEq).fderiv
  have ha : a ∈ c.source := mem_chart_source _ _
  have hc : MDifferentiableAt (Model I) (Model I) c (T 0) :=
    hZero.symm ▸ mdifferentiableAt_atlas (chart_mem_atlas _ _) ha
  have hD : L.comp (mfderiv (𝓘(ℝ, V)) (Model I) T 0) = L.comp N := by
    have h := (mfderiv_comp 0 hc hT).symm.trans ((mfderiv_eq_fderiv (f := c ∘ T) (x := (0 : V))).trans hTZ)
    change (mfderiv (Model I) (Model I) c (T 0)).comp (mfderiv (𝓘(ℝ, V)) (Model I) T 0) = Z at h
    rw [hZero] at h
    exact h
  obtain ⟨D, hL⟩ := isInvertible_mfderiv_extChartAt (I := Model I)
    (x := a) (y := a) (by simpa only [extChartAt_source] using ha)
  let D' : (I → ℝ) ≃L[ℝ] (I → ℝ) := D
  have hLin : (D' : (I → ℝ) →L[ℝ] (I → ℝ)) = L := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hL
    exact hL
  have hInj : Function.Injective L := hLin ▸ D'.injective
  apply ContinuousLinearMap.ext
  intro v
  apply hInj
  exact congrArg (fun B : V →L[ℝ] (I → ℝ) => B v) hD

set_option maxHeartbeats 3900000 in
/-- Compatible local exponential endpoints of a framed sphere produce
one smooth tube of uniform radius. At every base point its native
coordinates agree with a controlled normalized geodesic endpoint map. -/
theorem FramedSphereNormalEmbedding.exists_normalTube {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (p₀ : Sphere E)
    (hRank : m + Module.finrank ℝ V = Fintype.card I) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (Sphere E × V) M,
      tube.source = univ ×ˢ ball (0 : V) R ∧ (∀ y, tube (y, 0) = S.embedding y) ∧
      ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I) ∞ tube tube.source ∧
      ContMDiffOn (Model I) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target ∧
      ∀ y, ∃ X : (I → ℝ) × (I → ℝ) → I → ℝ,
        let a := S.embedding y
        let c := chartAt (I → ℝ) a
        coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a) X (c a) 1 ∧
        HasFDerivAt X (ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
          ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)) (c a, 0) ∧
        (c ∘ tube : Sphere E × V → I → ℝ) =ᶠ[𝓝 (y, (0 : V))] X ∘ S.phase a := by
  classical
  let : Nonempty (Sphere E) := ⟨p₀⟩
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  choose X hLoc hDX hZero hStay using fun p => S.exists_localExponential p hRank
  let a (p : Sphere E) := S.embedding p
  let c (p : Sphere E) := chartAt (I → ℝ) (a p)
  let g (p : Sphere E) := riemannianPreferredChartMatrix G (a p)
  let F (p : Sphere E) := (c p).symm ∘ X p ∘ S.phase (a p)
  let NormalModel := (𝓡 m).prod (𝓘(ℝ, V))
  let D (p : Sphere E) := {y | IsLocalDiffeomorphAt NormalModel (Model I) ∞ (F p) (y, 0) ∧
    F p (y, 0) = S.embedding y ∧ S.embedding y ∈ (c p).source ∧
      coordinateGeodesicEndpointsStayNear (g p) (X p) (c p (S.embedding y)) 1}
  have hD (p : Sphere E) : D p ∈ 𝓝 p := by
    obtain ⟨e, hE, hEq⟩ := hLoc p
    have hP : ∀ᶠ y in 𝓝 p, (y, (0 : V)) ∈ e.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (e.open_source.mem_nhds hE)
    have hN : ∀ᶠ y in 𝓝 p, S.embedding y ∈ (c p).source :=
      (S.smooth p).continuousAt.eventually ((c p).open_source.eventually_mem (mem_chart_source _ _))
    filter_upwards [hP, hZero p, hN, hStay p] with y hy h0 hChart hSt
    exact ⟨⟨e, hy, hEq⟩, h0, hChart, hSt⟩
  let B (p : Sphere E) := surgeryCylinderSphereChart (k := m) p
  have hB (p : Sphere E) : p ∈ (B p).source := by
    simpa only [B, surgeryCylinderSphereChart, realLinearModelChart_source] using mem_chart_source (EuclideanSpace ℝ (Fin m)) p
  let U (p : Sphere E) := (B p).symm ⁻¹' D p
  have hU (p : Sphere E) : U p ∈ 𝓝 (B p p) := by
    apply ((B p).symm.continuousAt ((B p).map_source (hB p))).preimage_mem_nhds
    rw [(B p).left_inv (hB p)]
    exact hD p
  obtain ⟨Y, r, _, hCore, hCompact, hCover⟩ := exists_finite_compact_chart_cores B hB U hU
  let Λ := {p // p ∈ Y}
  let K (i : Λ) := (B i.1).symm '' closedBall (B i.1 i.1) (r i.1)
  have hK (i : Λ) : IsCompact (K i) := (hCompact i.1 i.2).image_of_continuousOn
    ((B i.1).continuousOn_symm.mono (fun _ hx => (hCore i.1 i.2 hx).1))
  have hKD (i : Λ) (y : Sphere E) (hy : y ∈ K i) : y ∈ D i.1 := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hCore i.1 i.2 hz).2
  have hKC (p : Sphere E) : ∃ i, p ∈ K i := by
    obtain ⟨q, hq, hqB, hqp⟩ := hCover p
    exact ⟨⟨q, hq⟩, B q p, ball_subset_closedBall hqp, (B q).left_inv hqB⟩
  have hMatch (i j : Λ) (y : Sphere E) (hy : y ∈ K i ∩ K j) :
      F i.1 =ᶠ[𝓝 (y, (0 : V))] F j.1 := by
    have hI := hKD i y hy.1
    have hJ := hKD j y hy.2
    exact S.normalEndpoint_overlap (a i.1) (a j.1) y (X i.1) (X j.1) hI.2.2.1 hJ.2.2.1 hI.2.2.2 hJ.2.2.2
  obtain ⟨R, tube, hR, _, hSrc, hSection, hTube, hTi, hEq⟩ :=
    exists_compact_tube_of_compatible_local_endpoints (𝓡 m) (Model I) K hK hKC
      (fun i => F i.1) S.embedding S.injective (fun i y hy => (hKD i y hy).2.1)
      (fun i y hy => (hKD i y hy).1) hMatch zero_lt_one
  refine ⟨R, hR, tube, hSrc, hSection, hTube, hTi, ?_⟩
  intro y
  obtain ⟨i, hi⟩ := hKC y
  have hd := hKD i y hi
  have hY : S.embedding y ∈ (c y).source := mem_chart_source _ _
  have hStayY : coordinateGeodesicEndpointsStayNear (g y) (X y) (c y (S.embedding y)) 1 :=
    (hStay y).self_of_nhds
  have hTubeGerm : (tube : Sphere E × V → M) =ᶠ[𝓝 (y, (0 : V))] F y :=
    (hEq i y hi 0 (mem_ball_self hR)).trans
      (S.normalEndpoint_overlap (a i.1) (a y) y (X i.1) (X y) hd.2.2.1 hY hd.2.2.2 hStayY)
  let C := c y
  let z := C (S.embedding y)
  have hz : z ∈ C.target := C.map_source hY
  have hQ := S.phase_continuousAt (a y) y 0 hY
  have hQ₀ : S.phase (a y) (y, 0) = (z, 0) := S.phase_zero (a y) y
  have hQ' : Tendsto (S.phase (a y)) (𝓝 (y, (0 : V))) (𝓝 (z, 0)) := hQ₀ ▸ hQ.tendsto
  have hX : Tendsto (X y) (𝓝 (z, (0 : I → ℝ))) (𝓝 z) :=
    coordinateGeodesicEndpointsStayNear_tendsto (g y) (X y) z hStayY
  have hNear := (hX.comp hQ').eventually (C.open_target.eventually_mem hz)
  refine ⟨X y, hStayY, hDX y, ?_⟩
  filter_upwards [hTubeGerm, hNear] with w hw hw'
  change C (tube w) = X y (S.phase (a y) w)
  change tube w = C.symm (X y (S.phase (a y) w)) at hw
  exact (congrArg C hw).trans (C.right_inv hw')

end

end Uniruledness.AbelianCover
