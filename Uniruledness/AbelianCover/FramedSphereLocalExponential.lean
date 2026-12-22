import Uniruledness.AbelianCover.FramedSphereNormalCoordinates
import Uniruledness.AbelianCover.CoordinateNormalFrameSpan
import Uniruledness.AbelianCover.CoordinateNormalExponentialOpen

/-! Realize each local normal endpoint as a native smooth tubular chart. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type u) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

set_option maxHeartbeats 3300000 in
/-- At a point of the framed sphere the normalized normal exponential
is a native local diffeomorphism. Nearby base parameters retain the
original zero section and the geodesic trajectory control. -/
theorem FramedSphereNormalEmbedding.exists_localExponential {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (p : Sphere E)
    (hRank : m + Module.finrank ℝ V = Fintype.card I) :
    let c := chartAt (I → ℝ) (S.embedding p)
    let g := riemannianPreferredChartMatrix G (S.embedding p)
    ∃ X : (I → ℝ) × (I → ℝ) → I → ℝ,
      let F := c.symm ∘ X ∘ S.phase (S.embedding p)
      IsLocalDiffeomorphAt ((𝓡 m).prod (𝓘(ℝ, V))) (Model I) ∞ F (p, 0) ∧
      HasFDerivAt X (ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
        ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)) (c (S.embedding p), 0) ∧
      (∀ᶠ y in 𝓝 p, F (y, 0) = S.embedding y) ∧
      ∀ᶠ y in 𝓝 p, coordinateGeodesicEndpointsStayNear g X (c (S.embedding y)) 1 := by
  intro c g
  let a := S.embedding p
  let B := surgeryCylinderSphereChart (k := m) p
  let b := framedSphereBaseCoordinateMap (m := m) (I := I) S.embedding a p
  let ν := framedSphereNormalCoordinateFrame (m := m) (I := I) S.embedding S.normal a p
  let z := B p
  have hpB : p ∈ B.source := by
    simpa only [B, surgeryCylinderSphereChart, realLinearModelChart_source] using mem_chart_source (EuclideanSpace ℝ (Fin m)) p
  have hzB : z ∈ B.target := B.map_source hpB
  have hz : B.symm z = p := B.left_inv hpB
  have hBase : S.embedding (B.symm z) ∈ c.source := by rw [hz]; exact mem_chart_source _ _
  have hbz : b z ∈ c.target := c.map_source hBase
  have hSM : ContinuousAt (S.embedding ∘ B.symm) z := ((S.smooth p).continuousAt.comp_of_eq (B.symm.continuousAt hzB) hz)
  have hNear : ∀ᶠ y in 𝓝 z, y ∈ B.target ∧ S.embedding (B.symm y) ∈ c.source :=
    (B.open_target.eventually_mem hzB).and (hSM.eventually (c.open_source.eventually_mem hBase))
  have hb : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ b y := hNear.mono fun y hy => (S.baseCoordinateMap_regular a p y hy.1 hy.2).1
  have hν : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ ν y := hNear.mono fun y hy => S.normal_smooth a p y hy.1 hy.2
  have hS := (S.baseCoordinateMap_regular a p z hzB hBase).2
  obtain ⟨hN, hOrth⟩ := S.normalCoordinateFrame_gram a p z hzB hBase
  have hDim : Module.finrank ℝ (Fin m → ℝ) + Module.finrank ℝ V = Fintype.card I := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hRank
  obtain ⟨L, hL⟩ := exists_coordinateNormalFrame_linearEquiv (g (b z)) (fderiv ℝ b z) (ν z) hS hN hOrth hDim
  have hDet : IsUnit (g (b z)).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (riemannianMetricCoordinateMatrix_posDef G a (ContinuousLinearEquiv.refl ℝ (I → ℝ)) _ hbz).isUnit
  let : IsManifold (Model I) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model I) ∞ M)
  have hg (i j : I) : ContDiffOn ℝ ∞ (fun y => g y i j) c.target := fun y hy =>
    (riemannianMetricCoordinateMatrix_contDiffAt G a (ContinuousLinearEquiv.refl ℝ (I → ℝ)) y hy i j).contDiffWithinAt
  obtain ⟨X, P, hP, hP₀, hPX, hPSm, hPInv, hDX, hZero, hStay⟩ :=
    exists_coordinateNormalExponential_openChart g c.open_target b ν z hbz hDet hg hb hν
      (fderiv ℝ b z) ((hb.self_of_nhds.differentiableAt (by simp)).hasFDerivAt) L hL
  let C := B.prod (OpenPartialHomeomorph.refl V)
  let P' := C.trans P
  let D := P'.trans c.symm
  let F := c.symm ∘ X ∘ S.phase a
  have hC₀ : C (p, (0 : V)) = (z, 0) := rfl
  have hD₀ : (p, (0 : V)) ∈ D.source := by
    change ((p, (0 : V)) ∈ C.source ∧ C (p, 0) ∈ P.source) ∧ P (C (p, 0)) ∈ c.target
    rw [hC₀, hP₀]
    exact ⟨⟨⟨hpB, mem_univ _⟩, hP⟩, hbz⟩
  have hCsm : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) ((Model (Fin m)).prod (𝓘(ℝ, V))) ∞ C C.source :=
    (surgeryCylinderSphereChart_smooth p).1.prodMap contMDiffOn_id
  have hCinv : ContMDiffOn ((Model (Fin m)).prod (𝓘(ℝ, V))) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ C.symm C.target :=
    (surgeryCylinderSphereChart_smooth p).2.prodMap contMDiffOn_id
  have hPsm : ContMDiffOn ((Model (Fin m)).prod (𝓘(ℝ, V))) (Model I) ∞ P P.source := by
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    exact hPSm.contMDiffOn
  have hPi : ContMDiffOn (Model I) ((Model (Fin m)).prod (𝓘(ℝ, V))) ∞ P.symm P.target := by
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    exact hPInv.contMDiffOn
  have hDsm : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I) ∞ D D.source :=
    contMDiffOn_chart_symm.comp (hPsm.comp (hCsm.mono inter_subset_left) (fun _ hx => hx.2) |>.mono inter_subset_left)
      (fun _ hx => hx.2)
  have hDinv : ContMDiffOn (Model I) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ D.symm D.target :=
    (hCinv.comp (hPi.mono inter_subset_left) (fun _ hx => hx.2)).comp
      (contMDiffOn_chart.mono inter_subset_left) (fun _ hx => hx.2)
  let D' : PartialDiffeomorph ((𝓡 m).prod (𝓘(ℝ, V))) (Model I) (Sphere E × V) M ∞ :=
    { toPartialEquiv := D.toPartialEquiv, open_source := D.open_source, open_target := D.open_target
      contMDiffOn_toFun := hDsm, contMDiffOn_invFun := hDinv }
  have hEq (w : Sphere E × V) (hw : w ∈ D.source) : F w = D w := by
    have hwB : w.1 ∈ B.source := hw.1.1.1
    change c.symm (X (S.phase a w)) = c.symm (P (B w.1, w.2))
    rw [hPX]
    change c.symm (X (S.phase a w)) = c.symm (X (b (B w.1), ν (B w.1) w.2))
    change _ = c.symm (X (c (S.embedding (B.symm (B w.1))),
      mfderiv (Model I) (Model I) c (S.embedding (B.symm (B w.1))) (S.normal (B.symm (B w.1)) w.2)))
    rw [B.left_inv hwB]
    rfl
  have hP₀' : c (S.embedding p) = b z := by
    change c (S.embedding p) = c (S.embedding (B.symm z))
    rw [hz]
  refine ⟨X, ⟨D', hD₀, hEq⟩, ?_, ?_, ?_⟩
  · rw [hP₀']
    exact hDX
  · have hN : ∀ᶠ y in 𝓝 p, S.embedding y ∈ c.source :=
      (S.smooth p).continuousAt.eventually (c.open_source.eventually_mem (mem_chart_source _ _))
    have hC : Tendsto (c ∘ S.embedding) (𝓝 p) (𝓝 (b z)) := hP₀' ▸
      ((c.continuousAt (mem_chart_source _ _)).comp (S.smooth p).continuousAt).tendsto
    filter_upwards [hC.eventually hZero, hN] with y hy hyc
    change X (c (S.embedding y), (0 : I → ℝ)) = c (S.embedding y) at hy
    change c.symm (X (S.phase a (y, 0))) = _
    rw [S.phase_zero]
    exact (congrArg c.symm hy).trans (c.left_inv hyc)
  · have hC : Tendsto (c ∘ S.embedding) (𝓝 p) (𝓝 (b z)) := hP₀' ▸
      ((c.continuousAt (mem_chart_source _ _)).comp (S.smooth p).continuousAt).tendsto
    exact hC.eventually hStay

end

end Uniruledness.AbelianCover
