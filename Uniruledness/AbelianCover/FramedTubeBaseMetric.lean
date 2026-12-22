import Uniruledness.AbelianCover.FramedTubeChartMetricChange

/-! The induced base metric of a framed tube, read in sphere charts. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev NativeMetric :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

/-- The coordinate map of the tubular zero section into an ambient chart. -/
def framedTubeBaseCoordinateMap (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (p : Sphere E) (a : M) : (Fin m → ℝ) → I → ℝ :=
  fun z => chartAt (I → ℝ) a (tube ((surgeryCylinderSphereChart (k := m) p).symm z, 0))

/-- Read the induced base metric in the rescaled sphere coordinates.
The symmetric extension agrees with the native pullback throughout the chart domain. -/
def framedTubeBaseCoordinateMetric (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (p : Sphere E) (a : M) (z : Fin m → ℝ) :=
  let B := coordinateMetricPullback (riemannianPreferredChartMatrix G a) (framedTubeBaseCoordinateMap (I := I) tube p a) z
  (2 : ℝ)⁻¹ • (B + Bᵀ)

theorem framedTubeBaseCoordinateMetric_symm (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (p : Sphere E) (a : M) (z : Fin m → ℝ) (i j : Fin m) :
    framedTubeBaseCoordinateMetric G tube p a z i j = framedTubeBaseCoordinateMetric G tube p a z j i := by
  simp only [framedTubeBaseCoordinateMetric, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [add_comm]

theorem framedTubeBaseCoordinateMetric_eq_pullback (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (p : Sphere E) (a : M) (z : Fin m → ℝ)
    (hz : tube ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source) :
    framedTubeBaseCoordinateMetric G tube p a z =
      coordinateMetricPullback (riemannianPreferredChartMatrix G a) (framedTubeBaseCoordinateMap tube p a) z := by
  let F := framedTubeBaseCoordinateMap (I := I) (m := m) tube p a
  let g := riemannianPreferredChartMatrix G a
  let J := coordinateJacobianMatrix F z
  let B := coordinateMetricPullback g F z
  have hTar : F z ∈ (chartAt (I → ℝ) a).target := (chartAt (I → ℝ) a).map_source hz
  have hG : (g (F z)).PosDef :=
    riemannianMetricCoordinateMatrix_posDef G a (ContinuousLinearEquiv.refl ℝ (I → ℝ)) (F z) hTar
  have hB : Bᵀ = B := by
    have h := (isHermitian_conjTranspose_mul_mul J hG.isHermitian).eq
    simpa only [B, g, J, coordinateMetricPullback, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  change (2 : ℝ)⁻¹ • (B + Bᵀ) = B
  rw [hB, ← two_smul ℝ B, smul_smul]
  norm_num

set_option maxHeartbeats 1800000 in
/-- The induced base matrix is positive definite where the zero section
has injective differential in the ambient and base charts. -/
theorem framedTubeBaseCoordinateMetric_posDef (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (p : Sphere E) (a : M) (z : Fin m → ℝ)
    (hz : tube ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source)
    (hInj : Function.Injective (fderiv ℝ (framedTubeBaseCoordinateMap (I := I) tube p a) z)) :
    (framedTubeBaseCoordinateMetric G tube p a z).PosDef := by
  let F := framedTubeBaseCoordinateMap (I := I) (m := m) tube p a
  let g := riemannianPreferredChartMatrix G a
  let J := coordinateJacobianMatrix F z
  have hP : (g (F z)).PosDef := riemannianMetricCoordinateMatrix_posDef G a
    (ContinuousLinearEquiv.refl ℝ (I → ℝ)) _ ((chartAt (I → ℝ) a).map_source hz)
  rw [framedTubeBaseCoordinateMetric_eq_pullback G tube p a z hz]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · have h := isHermitian_conjTranspose_mul_mul J hP.isHermitian
    simpa only [g, F, J, coordinateMetricPullback, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · intro w hw
    simp only [star_trivial, coordinateMetricPullback_pair]
    have hw' : fderiv ℝ F z w ≠ 0 := fun h => hw (hInj (h.trans (map_zero _).symm))
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hw'

variable [NormedSpace ℝ V]

omit [DecidableEq I] in
/-- In a smooth framed tube, the zero-section map is smooth in the
rescaled sphere chart and in the ambient preferred chart. -/
theorem framedTubeBaseCoordinateMap_contDiffAt (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, I → ℝ) ∞ tube tube.source)
    (p : Sphere E) (a : M) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart (k := m) p).target)
    (hTubeZ : ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ tube.source)
    (ha : tube ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source) :
    ContDiffAt ℝ ∞ (framedTubeBaseCoordinateMap (I := I) tube p a) z := by
  let C := surgeryCylinderSphereChart (k := m) p
  have hCi := (surgeryCylinderSphereChart_smooth p).2.contMDiffAt (C.open_target.mem_nhds hz)
  have hP : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) ((𝓡 m).prod (𝓘(ℝ, V))) ∞
      (fun v => (C.symm v, (0 : V))) z := hCi.prodMk contMDiffAt_const
  have hT := hTube.contMDiffAt (tube.open_source.mem_nhds hTubeZ)
  have hA := ((contMDiffOn_chart (I := 𝓘(ℝ, I → ℝ)) (n := ∞) (x := a))).contMDiffAt
    ((chartAt (I → ℝ) a).open_source.mem_nhds ha)
  exact contMDiffAt_iff_contDiffAt.mp (hA.comp z (hT.comp z hP))

/-- The induced base coefficients are smooth on the base chart portion
lying in the framed tube and ambient chart. -/
theorem framedTubeBaseCoordinateMetric_contDiffAt (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, I → ℝ) ∞ tube tube.source)
    (p : Sphere E) (a : M) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart (k := m) p).target)
    (hTubeZ : ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ tube.source)
    (ha : tube ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source)
    (i j : Fin m) : ContDiffAt ℝ ∞ (fun w => framedTubeBaseCoordinateMetric G tube p a w i j) z := by
  let : IsManifold 𝓘(ℝ, I → ℝ) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, I → ℝ) ∞ M)
  let F := framedTubeBaseCoordinateMap (I := I) (m := m) tube p a
  let g := riemannianPreferredChartMatrix G a
  have hF : ContDiffAt ℝ ∞ F z := framedTubeBaseCoordinateMap_contDiffAt tube hTube p a z hz hTubeZ ha
  have hg (a' b' : I) : ContDiffAt ℝ ∞ (fun y => g y a' b') (F z) :=
    riemannianMetricCoordinateMatrix_contDiffAt G a (ContinuousLinearEquiv.refl ℝ (I → ℝ)) _
      ((chartAt (I → ℝ) a).map_source ha) a' b'
  simp only [framedTubeBaseCoordinateMetric, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact contDiffAt_const.mul ((coordinateMetricPullback_contDiffAt g F z (by simpa using hF) hg i j).add
    (coordinateMetricPullback_contDiffAt g F z (by simpa using hF) hg j i))

set_option maxHeartbeats 1900000 in
/-- Changing both ambient and base sphere charts pulls back the same
induced zero-section metric. -/
theorem framedTubeBaseCoordinateMetric_chartChange (G : NativeMetric (I := I) (M := M))
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, I → ℝ) ∞ tube tube.source)
    (p p' : Sphere E) (a a' : M) (y : Sphere E)
    (hy : y ∈ (surgeryCylinderSphereChart (k := m) p).source)
    (hy' : y ∈ (surgeryCylinderSphereChart (k := m) p').source) (hY : (y, 0) ∈ tube.source)
    (ha : tube (y, 0) ∈ (chartAt (I → ℝ) a).source) (ha' : tube (y, 0) ∈ (chartAt (I → ℝ) a').source) :
    let C := surgeryCylinderSphereChart (k := m) p
    let C' := surgeryCylinderSphereChart (k := m) p'
    let z := C y
    coordinateMetricPullback (framedTubeBaseCoordinateMetric G tube p' a') (C' ∘ C.symm) z =
      framedTubeBaseCoordinateMetric G tube p a z := by
  intro C C' z
  let u := C' ∘ C.symm
  let F (w : Fin m → ℝ) := tube (C.symm w, (0 : V))
  let F' (w : Fin m → ℝ) := tube (C'.symm w, (0 : V))
  have hC : C.symm z = y := C.left_inv hy
  have hC' : C'.symm (u z) = y := by
    change C'.symm (C' (C.symm z)) = y
    rw [hC, C'.left_inv hy']
  have hF : F z = tube (y, 0) := congrArg (fun v => tube (v, 0)) hC
  have hF' : F' (u z) = tube (y, 0) := congrArg (fun v => tube (v, 0)) hC'
  have hz : z ∈ C.target := C.map_source hy
  have hz' : u z ∈ C'.target := by
    change C' (C.symm z) ∈ C'.target
    rw [hC]
    exact C'.map_source hy'
  have hT : ContinuousAt F z := (tube.continuousAt (hC.symm ▸ hY)).comp
    ((C.symm.continuousAt hz).prodMk continuousAt_const)
  have hu : DifferentiableAt ℝ u z :=
    (surgeryCylinderSphereChart_transition_contDiffAt p p' y hy hy').differentiableAt (by simp)
  have ha₀ : F z ∈ (chartAt (I → ℝ) a).source := hF.symm ▸ ha
  have ha₁ : F' (u z) ∈ (chartAt (I → ℝ) a').source := hF'.symm ▸ ha'
  have hD : DifferentiableAt ℝ (chartAt (I → ℝ) a ∘ F) z :=
    (framedTubeBaseCoordinateMap_contDiffAt tube hTube p a z hz (hC.symm ▸ hY) ha₀).differentiableAt (by simp)
  have hD' : DifferentiableAt ℝ (chartAt (I → ℝ) a' ∘ F') (u z) :=
    (framedTubeBaseCoordinateMap_contDiffAt tube hTube p' a' (u z) hz' (hC'.symm ▸ hY) ha₁).differentiableAt (by simp)
  have hNear : ∀ᶠ w in 𝓝 z, C.symm w ∈ C'.source :=
    (C.symm.continuousAt hz).eventually (hC.symm ▸ C'.open_source.eventually_mem hy')
  have hEq : F =ᶠ[𝓝 z] F' ∘ u := hNear.mono fun w hw => by
    change tube (C.symm w, 0) = tube (C'.symm (C' (C.symm w)), 0)
    rw [C'.left_inv hw]
  have h := coordinateMetricPullback_same_native_map G a a' F F' u z (hF.symm ▸ ha) (hF.symm ▸ ha') hT hu hD hD' hEq
  have hOld := framedTubeBaseCoordinateMetric_eq_pullback G tube p a z ha₀
  have hNew := framedTubeBaseCoordinateMetric_eq_pullback G tube p' a' (u z) ha₁
  change coordinateMetricPullback (framedTubeBaseCoordinateMetric G tube p' a') u z = _
  rw [hOld]
  refine Eq.trans ?_ h.symm
  unfold coordinateMetricPullback
  change _ * framedTubeBaseCoordinateMetric G tube p' a' (u z) * _ =
    _ * coordinateMetricPullback (riemannianPreferredChartMatrix G a') (framedTubeBaseCoordinateMap tube p' a') (u z) * _
  rw [hNew]

set_option maxHeartbeats 2200000 in
/-- The zero section of a smooth framed tube is an immersion. Its
coordinate differential has the left inverse obtained by applying the
inverse tube and then projecting to the sphere coordinate. -/
theorem framedTubeBaseCoordinateMap_fderiv_injective (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, I → ℝ) ∞ tube tube.source)
    (hTi : ContMDiffOn 𝓘(ℝ, I → ℝ) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    (p : Sphere E) (a : M) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart (k := m) p).target)
    (hTubeZ : ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ tube.source)
    (ha : tube ((surgeryCylinderSphereChart (k := m) p).symm z, 0) ∈ (chartAt (I → ℝ) a).source) :
    Function.Injective (fderiv ℝ (framedTubeBaseCoordinateMap (I := I) tube p a) z) := by
  let B := surgeryCylinderSphereChart (k := m) p
  let A := chartAt (I → ℝ) a
  let P (w : Fin m → ℝ) := (B.symm w, (0 : V))
  let F := framedTubeBaseCoordinateMap (I := I) (m := m) tube p a
  let S := B ∘ Prod.fst ∘ tube.symm ∘ A.symm
  let x := F z
  have hx : x ∈ A.target := A.map_source ha
  have hEx : A.symm x = tube (P z) := A.left_inv ha
  have hPy : P z ∈ tube.source := hTubeZ
  have hC : (tube.symm (A.symm x)).1 = B.symm z := by rw [hEx, tube.left_inv hPy]
  have hD : DifferentiableAt ℝ F z :=
    (framedTubeBaseCoordinateMap_contDiffAt tube hTube p a z hz hTubeZ ha).differentiableAt (by simp)
  have hAi : MDifferentiableAt 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) A.symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
  have hTgt : A.symm x ∈ tube.target := hEx.symm ▸ tube.map_source hPy
  have hT : MDifferentiableAt 𝓘(ℝ, I → ℝ) ((𝓡 m).prod (𝓘(ℝ, V))) tube.symm (A.symm x) :=
    (hTi.contMDiffAt (tube.open_target.mem_nhds hTgt)).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Fin m → ℝ) B (tube.symm (A.symm x)).1 := by
    rw [hC]
    exact ((surgeryCylinderSphereChart_smooth p).1.contMDiffAt (B.open_source.mem_nhds (B.map_target hz))).mdifferentiableAt (by simp)
  have hS : DifferentiableAt ℝ S x := (hB.comp x (hT.comp x hAi).fst).differentiableAt
  have hP : ContinuousAt P z := (B.symm.continuousAt hz).prodMk continuousAt_const
  have hNear : ∀ᶠ w in 𝓝 z, P w ∈ tube.source := hP.eventually (tube.open_source.eventually_mem hPy)
  have hNear' : ∀ᶠ w in 𝓝 z, tube (P w) ∈ A.source :=
    ((tube.continuousAt hPy).comp hP).eventually (A.open_source.eventually_mem ha)
  have hEq : S ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [hNear, hNear', B.open_target.eventually_mem hz] with w hw hwA hwB
    change B (tube.symm (A.symm (A (tube (P w))))).1 = w
    rw [A.left_inv hwA, tube.left_inv hw]
    exact B.right_inv hwB
  have hInv : (fderiv ℝ S x).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
    rw [← fderiv_comp z hS hD, hEq.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective (fun w => congrArg (fun T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) => T w) hInv)

end

end Uniruledness.AbelianCover
