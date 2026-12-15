import Uniruledness.AbelianCover.FramedTubeShortTimeFlow
import Uniruledness.AbelianCover.FramedTubeBaseMetric
import Uniruledness.AbelianCover.CoordinateStereographicNormalTube

/-! Local geodesic collar data from a normalized framed tube. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev NativeMetric :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

/-- Geodesic and limiting-metric germs near one point of the two
sphere factors. The phase describes the actual framed tube. -/
structure LocalFramedGeodesicChart (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (y : Sphere E × Sphere V) where
  ambientCenter : M
  phase : ℝ × Slice m n → (I → ℝ) × (I → ℝ)
  position :
    let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    ∀ᶠ w in 𝓝 ((0 : ℝ), C y),
      ContDiffAt ℝ ∞ phase w ∧
      let x := tube ((C.symm w.2).1, w.1 • ((C.symm w.2).2 : V))
      x ∈ (chartAt (I → ℝ) ambientCenter).source ∧ chartAt (I → ℝ) ambientCenter x = (phase w).1
  gauss :
    let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    let g := riemannianPreferredChartMatrix G ambientCenter
    ∀ᶠ w in 𝓝 ((0 : ℝ), C y),
      coordinateGeodesicCollarPullbackMetric g phase (collarCoordinatePoint w.1 w.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g phase) (collarCoordinatePoint w.1 w.2)
  angular_zero :
    let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    ∀ᶠ w in 𝓝 (C y), ∀ i, coordinateGeodesicAngularDifferential phase i (0, w) = 0
  mixed_zero :
    let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    let g := riemannianPreferredChartMatrix G ambientCenter
    ∀ᶠ w in 𝓝 (C y), ∀ i j, fderiv ℝ (coordinateGeodesicAngularDifferential phase i) (0, w) (1, 0) ⬝ᵥ
      (g (phase (0, w)).1 *ᵥ coordinateGeodesicTangentDifferential phase j (0, w)) = 0
  angular_round :
    let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    let g := riemannianPreferredChartMatrix G ambientCenter
    ∀ᶠ w in 𝓝 (C y), ∀ i j, fderiv ℝ (coordinateGeodesicAngularDifferential phase i) (0, w) (1, 0) ⬝ᵥ
      (g (phase (0, w)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential phase j) (0, w) (1, 0)) =
      conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection w) i j
  base_limit :
    let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
    let g := riemannianPreferredChartMatrix G ambientCenter
    ∀ᶠ w in 𝓝 (C y), ∀ i j, coordinateGeodesicTangentDifferential phase i (0, w) ⬝ᵥ
      (g (phase (0, w)).1 *ᵥ coordinateGeodesicTangentDifferential phase j (0, w)) =
      framedTubeBaseCoordinateMetric G tube y.1 ambientCenter (secondCoordinateProjection w) i j

set_option maxHeartbeats 5300000 in
/-- In a native framed tube that agrees locally with the normalized
exponential, a smooth orthonormal normal frame determines the local
geodesic phase and all its required limiting metric blocks. -/
theorem exists_localFramedGeodesicChart (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, I → ℝ) ∞ tube tube.source)
    (hTi : ContMDiffOn 𝓘(ℝ, I → ℝ) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {R : ℝ} (hR : 0 < R) (hSrc : tube.source = univ ×ˢ ball (0 : V) R) (hn : 1 < n)
    (y : Sphere E × Sphere V) (a : M) (ha : tube (y.1, 0) ∈ (chartAt (I → ℝ) a).source)
    (ν : (Fin m → ℝ) → V →L[ℝ] (I → ℝ)) (X : (I → ℝ) × (I → ℝ) → I → ℝ) :
    let B := surgeryCylinderSphereChart (k := m) y.1
    let g := riemannianPreferredChartMatrix G a
    let b := framedTubeBaseCoordinateMap tube y.1 a
    coordinateGeodesicEndpointsStayNear g X (b (B y.1)) 1 →
    (∀ᶠ w in 𝓝 (B y.1), ContDiffAt ℝ ∞ ν w ∧
      (∀ v v' : V, ν w v ⬝ᵥ (g (b w) *ᵥ ν w v') = ⟪v, v'⟫_ℝ) ∧
      ∀ (v : V) (u : Fin m → ℝ), ν w v ⬝ᵥ (g (b w) *ᵥ fderiv ℝ b w u) = 0) →
    (∀ᶠ w in 𝓝 (y.1, (0 : V)), chartAt (I → ℝ) a (tube w) = X (b (B w.1), ν (B w.1) w.2)) →
    Nonempty (LocalFramedGeodesicChart (m := m) (n := n) G tube y) := by
  intro B g b hX hν hNorm
  let C := surgerySphereSliceChart (m := m) (n := n) y.1 y.2
  let z₀ := C y
  let Q := secondCoordinateProjection (I := Fin n) (J := Fin m)
  let W := (chartAt (I → ℝ) a).target
  have hy := surgerySphereSliceChart_mem_source (m := m) (n := n) y.1 y.2
  have hz : z₀ ∈ C.target := C.map_source hy
  have hzY : C.symm z₀ = y := C.left_inv hy
  have hzB : Q z₀ = B y.1 := rfl
  have hyB := (surgerySphereSliceChart_source (m := m) (n := n) y.1 y.2 y).mp hy |>.1
  have hB₀ : B.symm (Q z₀) = y.1 := by rw [hzB]; exact B.left_inv hyB
  have hT : (y.1, (0 : V)) ∈ tube.source := by rw [hSrc]; exact ⟨mem_univ _, mem_ball_self hR⟩
  have hb₀ : b (Q z₀) ∈ W := by
    change chartAt (I → ℝ) a (tube (B.symm (Q z₀), 0)) ∈ W
    rw [hB₀]
    exact (chartAt (I → ℝ) a).map_source ha
  let D (w : Fin m → ℝ) := (B.symm w, (0 : V))
  have ht₀ : D (Q z₀) ∈ tube.source := by rw [show D (Q z₀) = (y.1, 0) from congrArg (fun x => (x, 0)) hB₀]; exact hT
  have ha₀ : tube (D (Q z₀)) ∈ (chartAt (I → ℝ) a).source := by
    change tube (B.symm (Q z₀), 0) ∈ _
    rwa [hB₀]
  have hBZ : (Q z₀) ∈ B.target := hzB.symm ▸ B.map_source hyB
  have hD : ContinuousAt D (Q z₀) := (B.symm.continuousAt hBZ).prodMk continuousAt_const
  have hD' := (tube.continuousAt ht₀).comp hD
  have hClose : ∀ᶠ w in 𝓝 (Q z₀), w ∈ B.target ∧ D w ∈ tube.source ∧ tube (D w) ∈ (chartAt (I → ℝ) a).source :=
    (B.open_target.eventually_mem hBZ).and ((hD.eventually (tube.open_source.eventually_mem ht₀)).and
      (hD'.eventually ((chartAt (I → ℝ) a).open_source.eventually_mem ha₀)))
  have hb : ∀ᶠ w in 𝓝 (Q z₀), ContDiffAt ℝ ∞ b w := hClose.mono fun w hw =>
    framedTubeBaseCoordinateMap_contDiffAt tube hTube y.1 a w hw.1 hw.2.1 hw.2.2
  have hbInj := framedTubeBaseCoordinateMap_fderiv_injective tube hTube hTi y.1 a (Q z₀) hBZ ht₀ ha₀
  have hgPos (x : I → ℝ) (hx : x ∈ W) : (g x).PosDef :=
    riemannianMetricCoordinateMatrix_posDef G a (ContinuousLinearEquiv.refl ℝ (I → ℝ)) x hx
  have hDet : IsUnit (g (b (Q z₀))).det := (Matrix.isUnit_iff_isUnit_det _).mp (hgPos _ hb₀).isUnit
  have hBaseDet : IsUnit (coordinateGeodesicTubeBaseMetric g b (Q z₀)).det := by
    rw [coordinateGeodesicTubeBaseMetric_eq_pullback, ← framedTubeBaseCoordinateMetric_eq_pullback G tube y.1 a (Q z₀) ha₀]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (framedTubeBaseCoordinateMetric_posDef G tube y.1 a _ ha₀ hbInj).isUnit
  let : IsManifold 𝓘(ℝ, I → ℝ) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, I → ℝ) ∞ M)
  have hg (x : I → ℝ) (hx : x ∈ W) (i j : I) : ContDiffAt ℝ ∞ (fun w => g w i j) x :=
    riemannianMetricCoordinateMatrix_contDiffAt G a (ContinuousLinearEquiv.refl ℝ (I → ℝ)) x hx i j
  have hSym (x : I → ℝ) (hx : x ∈ W) (i j : I) : g x i j = g x j i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun (hgPos x hx).isHermitian.eq j) i
  let e := unitSphereStereographicOrthogonalBasis (n := n) y.2
  obtain ⟨O, ε, _, Ψ, hO, hzO, hε, _, hInit, hFlow, _, hZero, hMix, hRound, hBase⟩ :=
    exists_coordinateStereographicNormalTube_with_limiting_blocks g (chartAt (I → ℝ) a).open_target b ν
      (norm_eq_of_mem_sphere (-y.2)) (e : _ →L[ℝ] _) z₀
      (unitSphereStereographicOrthogonalBasis_inner y.2) (by simpa only [Fintype.card_fin] using hn)
      hb₀ hDet hBaseDet (fun i j x hx => (hg x hx i j).contDiffWithinAt) hSym hb (hzB.symm ▸ hν)
  have hProd : ∀ᶠ w in 𝓝 ((0 : ℝ), z₀), w ∈ Ioo (-ε) ε ×ˢ O :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩) (hO.mem_nhds hzO)
  have hΨ : ∀ᶠ w in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ w := hProd.mono fun w hw => (hFlow w.1 hw.1 w.2 hw.2).1
  have hΨ₀ : ContinuousAt Ψ ((0 : ℝ), z₀) := hΨ.self_of_nhds.continuousAt
  have hODE : ∀ᶠ w in 𝓝 ((0 : ℝ), z₀), HasDerivAt (fun x => Ψ (x, w.2))
      (coordinateGeodesicVectorField g (Ψ w)) w.1 := hProd.mono fun w hw => (hFlow w.1 hw.1 w.2 hw.2).2.1
  have hI : ∀ᶠ w in 𝓝 z₀, Ψ (0, w) = (b (Q w), ν (Q w) ((C.symm w).2 : V)) :=
    (hO.eventually_mem hzO).mono fun w hw => by
      rw [hInit w hw]
      congr 1
      rw [surgerySphereSliceChart_symm_apply]
      exact congrArg (ν (Q w)) (unitSphereRoundChartInverse_eq_scaledStereographicEmbedding y.2 _).symm
  have hX' : coordinateGeodesicEndpointsStayNear g X (b (Q z₀)) 1 := by rw [hzB]; exact hX
  have hν₀ : ContinuousAt ν (Q z₀) := by rw [hzB]; exact hν.self_of_nhds.1.continuousAt
  have hNorm' : ∀ᶠ w in 𝓝 ((C.symm z₀).1, (0 : V)),
      chartAt (I → ℝ) a (tube w) = X (b (B w.1), ν (B w.1) w.2) := by rw [hzY]; exact hNorm
  have hPos := framedTube_shortTimeFlow_position g X tube a y.1 y.2 z₀ b ν Ψ hz
    hb.self_of_nhds.continuousAt hν₀ hX' hDet (fun i j => (hg _ hb₀ i j).of_le (by simp)) hΨ₀ hODE hI hNorm'
  let P (w : ℝ × Slice m n) := ((C.symm w.2).1, w.1 • ((C.symm w.2).2 : V))
  have hC : ContinuousAt (fun w : ℝ × Slice m n => C.symm w.2) (0, z₀) :=
    (C.symm.continuousAt hz).comp continuousAt_snd
  have hP : ContinuousAt P (0, z₀) :=
    hC.fst.prodMk (continuousAt_fst.smul (continuous_subtype_val.continuousAt.comp hC.snd))
  have hP₀ : P (0, z₀) = (y.1, 0) := by simp [P, hzY]
  have hA : tube (P (0, z₀)) ∈ (chartAt (I → ℝ) a).source := by rw [hP₀]; exact ha
  have hNear : ∀ᶠ w in 𝓝 ((0 : ℝ), z₀), tube (P w) ∈ (chartAt (I → ℝ) a).source :=
    ((tube.continuousAt (hP₀.symm ▸ hT)).comp hP).eventually ((chartAt (I → ℝ) a).open_source.eventually_mem hA)
  have hBase' : ∀ᶠ w in 𝓝 z₀, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, w) ⬝ᵥ
      (g (Ψ (0, w)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, w)) =
      framedTubeBaseCoordinateMetric G tube y.1 a (Q w) i j := by
    have hNearB := (Q.continuous.continuousAt (x := z₀)).eventually hClose
    filter_upwards [hBase, hNearB] with w hw hW i j
    rw [hw i j, coordinateGeodesicTubeBaseMetric_eq_pullback, framedTubeBaseCoordinateMetric_eq_pullback _ _ _ _ _ hW.2.2]
  exact ⟨{
    ambientCenter := a
    phase := Ψ
    position := hΨ.and (hNear.and hPos)
    gauss := hProd.mono fun w hw => (hFlow w.1 hw.1 w.2 hw.2).2.2
    angular_zero := hZero
    mixed_zero := hMix
    angular_round := hRound
    base_limit := hBase' }⟩

end

end Uniruledness.AbelianCover
