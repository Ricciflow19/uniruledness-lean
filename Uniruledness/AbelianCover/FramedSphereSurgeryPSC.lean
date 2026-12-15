import Uniruledness.AbelianCover.FramedSphereNormalTube
import Uniruledness.AbelianCover.CompactFramedGeodesicFromLocal
import Uniruledness.AbelianCover.FramedGeodesicSurgeryPSC

/-! Positive scalar curvature for a single native framed sphere surgery. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {I E V M : Type u} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Coord (I : Type u) (n : ℕ) := I ⊕ Fin n → ℝ
private abbrev Model (I : Type u) (n : ℕ) [Fintype I] := 𝓘(ℝ, Coord I n)

set_option maxHeartbeats 2300000 in
/-- The framing is the vertical derivative of a tube with the prescribed
local normal exponential endpoints. -/
theorem FramedSphereNormalEmbedding.normal_mfderiv_of_tubeEndpoints
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    {G : ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := M) (Model I n))}
    (S : FramedSphereNormalEmbedding G E V m)
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hSection : ∀ y, tube (y, 0) = S.embedding y)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    {R : ℝ} (hR : 0 < R) (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (hExp : ∀ y, ∃ X : Coord I n × Coord I n → Coord I n,
      let a := S.embedding y
      let c := chartAt (Coord I n) a
      coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a) X (c a) 1 ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (Coord I n) (Coord I n) +
        ContinuousLinearMap.snd ℝ (Coord I n) (Coord I n)) (c a, 0) ∧
      (c ∘ tube : Sphere E × V → Coord I n) =ᶠ[𝓝 (y, (0 : V))] X ∘ S.phase a)
 :
    ∀ y, (mfderiv (𝓘(ℝ, V)) (Model I n) (fun v => tube (y, v)) 0 : V →L[ℝ] Coord I n) =
      S.normal y := by
  intro y
  obtain ⟨X, _, hDX, hEq⟩ := hExp y
  let L (v : V) := (y, v)
  have hL : ContMDiffAt (𝓘(ℝ, V)) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ L 0 :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hIn : L 0 ∈ tube.source := by rw [hSrc]; exact ⟨mem_univ _, mem_ball_self hR⟩
  have hT : MDifferentiableAt (𝓘(ℝ, V)) (Model I n) (tube ∘ L) 0 :=
    ((hTube.contMDiffAt (tube.open_source.mem_nhds hIn)).comp 0 hL).mdifferentiableAt (by simp)
  exact S.normal_mfderiv_of_normalEndpoint y (tube ∘ L) (hSection y) hT X hDX
    (hEq.comp_tendsto hL.continuousAt.tendsto)

set_option maxHeartbeats 4300000 in
/-- Normal exponential endpoint germs suffice for the framed PSC
construction in any disk on which the tube is a diffeomorphism. -/
theorem FramedSphereNormalEmbedding.surgeryPSC_of_tubeEndpoints_withRadius
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    {G : ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := M) (Model I n))}
    (S : FramedSphereNormalEmbedding G E V m)
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hSection : ∀ y, tube (y, 0) = S.embedding y)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTi : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {R : ℝ} (hR : 0 < R) (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (hExp : ∀ y, ∃ X : Coord I n × Coord I n → Coord I n,
      let a := S.embedding y
      let c := chartAt (Coord I n) a
      coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a) X (c a) 1 ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (Coord I n) (Coord I n) +
        ContinuousLinearMap.snd ℝ (Coord I n) (Coord I n)) (c a, 0) ∧
      (c ∘ tube : Sphere E × V → Coord I n) =ᶠ[𝓝 (y, (0 : V))] X ∘ S.phase a)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V) :
    HasFramedSurgeryPSCMetricWithRadius (n := n) eDisk tube := by
  have hLocal (y : Sphere E × Sphere V) :
      Nonempty (LocalFramedGeodesicChart (m := m) (n := n) G tube y) := by
    obtain ⟨X, hX, _, hEq⟩ := hExp y.1
    let a := S.embedding y.1
    have ha : S.embedding y.1 ∈ (chartAt (Coord I n) a).source := mem_chart_source _ _
    let c := chartAt (Coord I n) a
    let B := surgeryCylinderSphereChart (k := m) y.1
    let b := framedTubeBaseCoordinateMap (I := I ⊕ Fin n) (m := m) tube y.1 a
    let bS := framedSphereBaseCoordinateMap (I := I ⊕ Fin n) (m := m) S.embedding a y.1
    let ν := framedSphereNormalCoordinateFrame (I := I ⊕ Fin n) (m := m) S.embedding S.normal a y.1
    have hBase : b = bS := by
      funext w
      change c (tube (B.symm w, 0)) = c (S.embedding (B.symm w))
      rw [hSection]
    have hy : y.1 ∈ B.source :=
      ((surgerySphereSliceChart_source (m := m) (n := n) y.1 y.2 y).mp
        (surgerySphereSliceChart_mem_source (m := m) (n := n) y.1 y.2)).1
    have hz := B.map_source hy
    have hzy := B.left_inv hy
    have ha' : tube (y.1, 0) ∈ c.source := by rwa [hSection]
    refine exists_localFramedGeodesicChart G tube hTube hTi hR hSrc hn y a ha' ν X ?_ ?_ ?_
    · change coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a) X (b (B y.1)) 1
      rw [hBase, show bS (B y.1) = c (S.embedding y.1) from congrArg (c ∘ S.embedding) hzy]
      exact hX
    · have hSC : ContinuousAt (S.embedding ∘ B.symm) (B y.1) :=
        (S.smooth y.1).continuousAt.comp_of_eq (B.symm.continuousAt hz) hzy
      have hA : S.embedding (B.symm (B y.1)) ∈ c.source := hzy.symm ▸ ha
      filter_upwards [B.open_target.eventually_mem hz, hSC.eventually (c.open_source.eventually_mem hA)]
        with w hw hw'
      change ContDiffAt ℝ ∞ ν w ∧
        (∀ v v' : V, ν w v ⬝ᵥ (riemannianPreferredChartMatrix G a (b w) *ᵥ ν w v') = ⟪v, v'⟫_ℝ) ∧
        ∀ (v : V) (u : Fin m → ℝ),
          ν w v ⬝ᵥ (riemannianPreferredChartMatrix G a (b w) *ᵥ fderiv ℝ b w u) = 0
      rw [hBase]
      exact ⟨S.normal_smooth a y.1 w hw hw', S.normalCoordinateFrame_gram a y.1 w hw hw'⟩
    · filter_upwards [hEq, continuousAt_fst.eventually (B.open_source.eventually_mem hy)] with w hw hwB
      change c (tube w) = X (b (B w.1), ν (B w.1) w.2)
      rw [hBase]
      have hPhase : (bS (B w.1), ν (B w.1) w.2) = S.phase a w := by
        change (c (S.embedding (B.symm (B w.1))),
          mfderiv (Model I n) (Model I n) c (S.embedding (B.symm (B w.1)))
            (S.normal (B.symm (B w.1)) w.2)) = _
        rw [B.left_inv hwB]
        rfl
      rw [hPhase]
      exact hw
  obtain ⟨Y, ⟨A⟩⟩ := exists_compactFramedGeodesicData_of_local G tube hTube hTi hR hSrc hLocal
  exact exists_framedGeodesicSurgery_psc_of_compact_charts_withRadius eDisk hDisk hn p₀ q₀ G hG tube hTube hTi hSrc A

/-- The normal exponential endpoint construction with its underlying
radial reparametrization. -/
theorem FramedSphereNormalEmbedding.surgeryPSC_of_tubeEndpoints
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    {G : ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := M) (Model I n))}
    (S : FramedSphereNormalEmbedding G E V m)
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hSection : ∀ y, tube (y, 0) = S.embedding y)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTi : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {R : ℝ} (hR : 0 < R) (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (hExp : ∀ y, ∃ X : Coord I n × Coord I n → Coord I n,
      let a := S.embedding y
      let c := chartAt (Coord I n) a
      coordinateGeodesicEndpointsStayNear (riemannianPreferredChartMatrix G a) X (c a) 1 ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (Coord I n) (Coord I n) +
        ContinuousLinearMap.snd ℝ (Coord I n) (Coord I n)) (c a, 0) ∧
      (c ∘ tube : Sphere E × V → Coord I n) =ᶠ[𝓝 (y, (0 : V))] X ∘ S.phase a)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V) :
    HasFramedSurgeryPSCMetric (n := n) eDisk tube := by
  exact (S.surgeryPSC_of_tubeEndpoints_withRadius tube hSection hTube hTi hR hSrc hExp hG eDisk hDisk
    hn p₀ q₀).toSurgeryPSCMetric

set_option maxHeartbeats 4300000 in
/-- A smooth orthonormally framed sphere of codimension at least three
admits an exponential tube and a compact PSC surgery along that tube.
The zero section and the vertical derivative recover the given
embedding and framing. -/
theorem FramedSphereNormalEmbedding.exists_surgeryPSC
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (G : ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := M) (Model I n)))
    (S : FramedSphereNormalEmbedding G E V m)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (Sphere E × V) M,
      tube.source = univ ×ˢ ball (0 : V) R ∧ (∀ y, tube (y, 0) = S.embedding y) ∧
      (∀ y, (mfderiv (𝓘(ℝ, V)) (Model I n) (fun v => tube (y, v)) 0 : V →L[ℝ] Coord I n) =
        S.normal y) ∧
      ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source ∧
      ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target ∧
      HasFramedSurgeryPSCMetric (n := n) eDisk tube := by
  have hI : Fintype.card I = m + 1 := by
    rw [← Module.finrank_fintype_fun_eq_card ℝ, eDisk.toLinearEquiv.finrank_eq]
    exact Fact.out
  have hV : Module.finrank ℝ V = n + 1 := Fact.out
  have hRank : m + Module.finrank ℝ V = Fintype.card (I ⊕ Fin n) := by
    simp only [hV, Fintype.card_sum, Fintype.card_fin, hI]
    omega
  obtain ⟨R, hR, tube, hSrc, hSection, hTube, hTi, hExp⟩ := S.exists_normalTube p₀ hRank
  exact ⟨R, hR, tube, hSrc, hSection,
    S.normal_mfderiv_of_tubeEndpoints tube hSection hTube hR hSrc hExp, hTube, hTi,
    S.surgeryPSC_of_tubeEndpoints tube hSection hTube hTi hR hSrc hExp hG eDisk hDisk hn p₀ q₀⟩

end

end Uniruledness.AbelianCover
