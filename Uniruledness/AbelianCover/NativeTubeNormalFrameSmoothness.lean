import Uniruledness.AbelianCover.NativeTubeNormalFrame
import Uniruledness.AbelianCover.CoordinateNormalFrameSmoothness

/-! The intrinsic normal frame agrees locally with the smooth coordinate construction. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {I J E V M : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev TubeModel := (𝓡 m).prod (Model V)
private abbrev Coord (m : ℕ) (J : Type*) := Fin m ⊕ J → ℝ
private abbrev Metric :=
  ContMDiffRiemannianMetric (Model (I → ℝ)) ∞ (I → ℝ) (TangentSpace (M := M) (Model (I → ℝ)))

private def normalTubeInput (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) (x : Coord m J) : Sphere E × V :=
  ((surgeryCylinderSphereChart (k := m) p).symm (firstCoordinateProjection x),
    b (secondCoordinateProjection x))

private def normalTubeCoordinateMap (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (a : M) (p : Sphere E) : Coord m J → I → ℝ :=
  chartAt (I → ℝ) a ∘ T ∘ normalTubeInput (m := m) b p

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalTubeCoordinateData (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel (m := m) (V := V)) (Model (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (I → ℝ)) (TubeModel (m := m) (V := V)) ∞ T.symm T.target)
    (hZero : ∀ p : Sphere E, (p, 0) ∈ T.source)
    (b : (J → ℝ) ≃L[ℝ] V) (a : M) (p : Sphere E) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart (k := m) p).target)
    (ha : T ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source) :
    let F := normalTubeCoordinateMap (I := I) (m := m) T b a p
    let g := riemannianPreferredChartMatrix G a
    ContDiffAt ℝ ∞ F (Sum.elim z 0) ∧
      (coordinateMetricPullback g F (Sum.elim z 0)).PosDef ∧
      framedSphereNormalCoordinateFrame (I := I) (fun q => T (q, 0))
        (nativeTubeNormalFrame (m := m) G T b) a p z = coordinateTubeNormalFrame F g b z := by
  let B := surgeryCylinderSphereChart (k := m) p
  let c := chartAt (I → ℝ) a
  let q := B.symm z
  let x : Coord m J := Sum.elim z 0
  let F := normalTubeCoordinateMap (I := I) (m := m) T b a p
  let y := T (q, 0)
  let g := riemannianPreferredChartMatrix G a
  have hB := (surgeryCylinderSphereChart_smooth (k := m) p).2
  have hIn : normalTubeInput (m := m) b p x = (q, 0) := by
    change (B.symm z, b 0) = _
    rw [map_zero]
  have hC : ContMDiffAt (Model (I → ℝ)) (Model (I → ℝ)) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds ha)
  have hBt : ContMDiffAt (Model (Fin m → ℝ)) (𝓡 m) ∞ B.symm z :=
    hB.contMDiffAt (B.open_target.mem_nhds hz)
  have hTube : ContMDiffAt (TubeModel (m := m) (V := V)) (Model (I → ℝ)) ∞ T (q, 0) :=
    hT.contMDiffAt (T.open_source.mem_nhds (hZero q))
  let P₁ : Coord m J →L[ℝ] (Fin m → ℝ) := firstCoordinateProjection
  let P₂ : Coord m J →L[ℝ] (J → ℝ) := secondCoordinateProjection
  have hP₁ : ContDiff ℝ ∞ P₁ := P₁.contDiff
  have hP₂ : ContDiff ℝ ∞ P₂ := P₂.contDiff
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hInSm : ContMDiffAt (Model (Coord m J)) (TubeModel (m := m) (V := V)) ∞ (normalTubeInput (m := m) b p) x :=
    (hBt.comp x hP₁.contMDiff.contMDiffAt).prodMk
      (hb.contMDiff.contMDiffAt.comp x hP₂.contMDiff.contMDiffAt)
  have hF : ContDiffAt ℝ ∞ F x := by
    apply contMDiffAt_iff_contDiffAt.mp
    have ht := (show ContMDiffAt (TubeModel (m := m) (V := V)) (Model (I → ℝ)) ∞ T (normalTubeInput (m := m) b p x) by
      rw [hIn]; exact hTube).comp x hInSm
    have hc : ContMDiffAt (Model (I → ℝ)) (Model (I → ℝ)) ∞ c ((T ∘ normalTubeInput (m := m) b p) x) := by
      change ContMDiffAt (Model (I → ℝ)) (Model (I → ℝ)) ∞ c (T (normalTubeInput (m := m) b p x))
      rw [hIn]
      exact hC
    exact hc.comp x ht
  let B' : PartialDiffeomorph (Model (Fin m → ℝ)) (𝓡 m) (Fin m → ℝ) (Sphere E) ∞ :=
    { toPartialEquiv := B.symm.toPartialEquiv, open_source := B.open_target, open_target := B.open_source
      contMDiffOn_toFun := hB, contMDiffOn_invFun := (surgeryCylinderSphereChart_smooth (k := m) p).1 }
  obtain ⟨A₀, hA₀⟩ := (B'.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv (by simp)
  let A : (Fin m → ℝ) ≃L[ℝ] Euc m := A₀
  have hA : HasMFDerivAt (Model (Fin m → ℝ)) (𝓡 m) B.symm z
      (A : (Fin m → ℝ) →L[ℝ] Euc m) :=
    hA₀.symm ▸ (hBt.mdifferentiableAt (by simp)).hasMFDerivAt
  let X := realProductCoordinateBasis A b
  have hDIn : HasMFDerivAt (Model (Coord m J)) (TubeModel (m := m) (V := V))
      (normalTubeInput (m := m) b p) x (X : Coord m J →L[ℝ] (Euc m × V)) := by
    have hPr₁ : HasMFDerivAt (Model (Coord m J)) (Model (Fin m → ℝ))
        firstCoordinateProjection x firstCoordinateProjection :=
      hasMFDerivAt_iff_hasFDerivAt.mpr firstCoordinateProjection.hasFDerivAt
    have hPr₂ : HasMFDerivAt (Model (Coord m J)) (Model V)
        (b ∘ secondCoordinateProjection) x (b.toContinuousLinearMap.comp secondCoordinateProjection) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (b.toContinuousLinearMap.comp secondCoordinateProjection).hasFDerivAt
    exact (HasMFDerivAt.comp x hA hPr₁).prodMk hPr₂
  have hDT := (hTube.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDT' : HasMFDerivAt (TubeModel (m := m) (V := V)) (Model (I → ℝ)) T (normalTubeInput (m := m) b p x)
      (nativeTubeDerivative (I := I) (m := m) T q) := by rw [hIn]; exact hDT
  have hDC := (hC.mdifferentiableAt (by simp)).hasMFDerivAt
  let K : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model (I → ℝ)) (Model (I → ℝ)) c y
  have hDC' : HasMFDerivAt (Model (I → ℝ)) (Model (I → ℝ)) c ((T ∘ normalTubeInput (m := m) b p) x) K := by
    change HasMFDerivAt (Model (I → ℝ)) (Model (I → ℝ)) c (T (normalTubeInput (m := m) b p x)) K
    rw [hIn]
    exact hDC
  have hFD : fderiv ℝ F x = K.comp ((nativeTubeDerivative (I := I) (m := m) T q).comp X.toContinuousLinearMap) :=
    (hasMFDerivAt_iff_hasFDerivAt.mp (HasMFDerivAt.comp x hDC' (HasMFDerivAt.comp x hDT' hDIn))).fderiv
  have hFx : F x = c y := by
    change c (T (normalTubeInput (m := m) b p x)) = c y
    rw [hIn]
  have hLeft (v : I → ℝ) :
      mfderiv (Model (I → ℝ)) (Model (I → ℝ)) c.symm (c y) (K v) = v := by
    have hEq : c.symm ∘ c =ᶠ[𝓝 y] id :=
      (c.open_source.eventually_mem ha).mono fun x hx => c.left_inv hx
    have hCInv : MDifferentiableAt (Model (I → ℝ)) (Model (I → ℝ)) c.symm (c y) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (c.map_source ha)
    have hD := mfderiv_comp y hCInv hDC.mdifferentiableAt
    rw [hEq.mfderiv_eq, mfderiv_id] at hD
    exact (congrArg (fun L : (I → ℝ) →L[ℝ] (I → ℝ) => L v) hD).symm
  have hGram : coordinateMetricPullback g F x = nativeTubeGramWithBasis G T A b q := by
    ext i j
    rw [coordinateMetricPullback_apply, hFD, hFx]
    simp only [ContinuousLinearMap.comp_apply]
    rw [realMetricCoordinateMatrix_pair_chartInverse G a _ _ _ (c.map_source ha), hLeft, hLeft]
    have hcy : (chartAt (I → ℝ) a).symm (c y) = T (q, 0) := c.left_inv ha
    rw [hcy]
    have h := nativeTubeGramWithBasis_pair G T A b q (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] at h
    exact h.symm
  have hQ := nativeTubeGramWithBasis_posDef G T hT hTi A b q (hZero q)
  have hP := nativeTubeGram_posDef G T hT hTi b q (hZero q)
  refine ⟨hF, hGram.symm ▸ hQ, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change K ((nativeTubeNormalFrame (m := m) G T b q) v) = coordinateTubeNormalFrame F g b z v
  rw [← nativeTubeNormalFrameWithBasis_eq G T A b q hP]
  unfold nativeTubeNormalFrameWithBasis coordinateTubeNormalFrame
  change K (nativeTubeDerivative T q (X
      (blockMetricOrthonormalFrame (nativeTubeGramWithBasis G T A b q).toBlocks₁₁
        (nativeTubeGramWithBasis G T A b q).toBlocks₁₂ (nativeTubeGramWithBasis G T A b q).toBlocks₂₂ (b.symm v)))) =
    fderiv ℝ F x (blockMetricOrthonormalFrame (coordinateMetricPullback g F x).toBlocks₁₁
      (coordinateMetricPullback g F x).toBlocks₁₂ (coordinateMetricPullback g F x).toBlocks₂₂ (b.symm v))
  rw [hGram, hFD]
  rfl

set_option maxHeartbeats 5800000 in
/-- The native orthonormal normal frame of a smooth tube is smooth in
the sphere and ambient coordinates used for the normal exponential map. -/
theorem nativeTubeNormalFrame_smooth (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel (m := m) (V := V)) (Model (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (I → ℝ)) (TubeModel (m := m) (V := V)) ∞ T.symm T.target)
    (hZero : ∀ p : Sphere E, (p, 0) ∈ T.source)
    (b : (J → ℝ) ≃L[ℝ] V) (a : M) (p : Sphere E) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart (k := m) p).target)
    (ha : T ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source) :
    ContDiffAt ℝ ∞ (framedSphereNormalCoordinateFrame (I := I) (fun q => T (q, 0))
      (nativeTubeNormalFrame (m := m) G T b) a p) z := by
  let B := surgeryCylinderSphereChart (k := m) p
  let c := chartAt (I → ℝ) a
  let F := normalTubeCoordinateMap (I := I) (m := m) T b a p
  let g := riemannianPreferredChartMatrix G a
  let y := T (B.symm z, 0)
  have hB := B.symm.continuousAt hz
  let input (x : Fin m → ℝ) : Sphere E × V := (B.symm x, 0)
  have hIn : ContinuousAt input z := hB.prodMk continuousAt_const
  have hTz : ContinuousAt (T : Sphere E × V → M) (input z) :=
    hT.continuousOn.continuousAt (T.open_source.mem_nhds (hZero (B.symm z)))
  have hComp : ContinuousAt (T ∘ input) z := hTz.comp hIn
  have hNear : ∀ᶠ x in 𝓝 z, x ∈ B.target ∧ T (B.symm x, 0) ∈ c.source :=
    (B.open_target.eventually_mem hz).and (hComp.eventually (c.open_source.eventually_mem ha))
  obtain ⟨hF, _, _⟩ := normalTubeCoordinateData G T hT hTi hZero b a p z hz ha
  have hP : ∀ᶠ x in 𝓝 z, (coordinateMetricPullback g F (Sum.elim x 0)).PosDef := by
    filter_upwards [hNear] with x hx
    exact (normalTubeCoordinateData G T hT hTi hZero b a p x hx.1 hx.2).2.1
  have hFz : F (Sum.elim z 0) = c y := by
    change c (T (B.symm z, b 0)) = c y
    rw [map_zero]
  have hg (i j : I) : ContDiffAt ℝ ∞ (fun x => g x i j) (F (Sum.elim z 0)) := by
    rw [hFz]
    let : IsManifold (Model (I → ℝ)) ((∞ : ℕ∞ω) + 1) M := by
      simpa using (inferInstance : IsManifold (Model (I → ℝ)) ∞ M)
    exact riemannianMetricCoordinateMatrix_contDiffAt G a
      (ContinuousLinearEquiv.refl ℝ (I → ℝ)) (c y) (c.map_source ha) i j
  have hSm := coordinateTubeNormalFrame_contDiffAt F g b z hF hg hP
  apply hSm.congr_of_eventuallyEq
  filter_upwards [hNear] with x hx
  exact (normalTubeCoordinateData G T hT hTi hZero b a p x hx.1 hx.2).2.2

end

end Uniruledness.AbelianCover
