import Uniruledness.AbelianCover.CompactSurgerySphereCharts
import Uniruledness.AbelianCover.NativeTubeSliceMetricChange

/-! Actual tube maps give compatible geodesic coordinates on stereographic overlaps. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev NativeMetric :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

/-- Rescaled stereographic chart changes are smooth at points of overlap. -/
theorem surgeryCylinderSphereChart_transition_contDiffAt {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} [Fact (Module.finrank ℝ X = k + 1)] (p p' : Sphere X) (y : Sphere X)
    (hy : y ∈ (surgeryCylinderSphereChart (k := k) p).source)
    (hy' : y ∈ (surgeryCylinderSphereChart (k := k) p').source) :
    ContDiffAt ℝ ∞ (surgeryCylinderSphereChart (k := k) p' ∘ (surgeryCylinderSphereChart (k := k) p).symm)
      (surgeryCylinderSphereChart (k := k) p y) := by
  let c := surgeryCylinderSphereChart (k := k) p
  let c' := surgeryCylinderSphereChart (k := k) p'
  have hInv := ((surgeryCylinderSphereChart_smooth p).2.contMDiffAt (c.open_target.mem_nhds (c.map_source hy)))
  have hY : c.symm (c y) = y := c.left_inv hy
  have h := (surgeryCylinderSphereChart_smooth p').1.contMDiffAt (c'.open_source.mem_nhds hy')
  exact contMDiffAt_iff_contDiffAt.mp ((hY.symm ▸ h).comp (c y) hInv)

set_option maxHeartbeats 2800000 in
/-- Compare the slice metrics in two sphere charts at the same point
of the same framed tube. The two local phases only need to match the
corresponding native position maps as germs. -/
theorem coordinateGeodesicSlicePullbackMetric_framedTube_overlap
    (G : NativeMetric (I := I) (M := M)) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (p p' : Sphere E) (q q' : Sphere V) (x x' : M) (y : Sphere E × Sphere V)
    (hy : y ∈ (surgerySphereSliceChart (m := m) (n := n) p q).source)
    (hy' : y ∈ (surgerySphereSliceChart (m := m) (n := n) p' q').source)
    (hx : tube (y.1, r • (y.2 : V)) ∈ (chartAt (I → ℝ) x).source)
    (hx' : tube (y.1, r • (y.2 : V)) ∈ (chartAt (I → ℝ) x').source)
    (Ψ Ψ' : ℝ × Slice m n → (I → ℝ) × (I → ℝ)) :
    let C := surgerySphereSliceChart (m := m) (n := n) p q
    let C' := surgerySphereSliceChart (m := m) (n := n) p' q'
    let z := C y
    let z' := C' y
    let F (w : Slice m n) := tube ((C.symm w).1, r • ((C.symm w).2 : V))
    let F' (w : Slice m n) := tube ((C'.symm w).1, r • ((C'.symm w).2 : V))
    let U := coordinateProductMap
      (surgeryCylinderSphereChart (k := n) q' ∘ (surgeryCylinderSphereChart (k := n) q).symm)
      (surgeryCylinderSphereChart (k := m) p' ∘ (surgeryCylinderSphereChart (k := m) p).symm)
    DifferentiableAt ℝ Ψ (r, z) → DifferentiableAt ℝ Ψ' (r, z') →
    ((fun w => (Ψ (r, w)).1) =ᶠ[𝓝 z] chartAt (I → ℝ) x ∘ F) →
    ((fun w => (Ψ' (r, w)).1) =ᶠ[𝓝 z'] chartAt (I → ℝ) x' ∘ F') →
    coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G x) Ψ r z =
      coordinateMetricPullback (coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G x') Ψ' r) U z := by
  intro C C' z z' F F' U hΨ hΨ' hF hF'
  have hU : U = C' ∘ C.symm := (surgerySphereSliceChart_transition p p' q q').symm
  have hz : z ∈ C.target := C.map_source hy
  have hzY : C.symm z = y := C.left_inv hy
  have hUz : U z = z' := by rw [hU]; exact congrArg C' hzY
  have hP : F z = tube (y.1, r • (y.2 : V)) := by
    change tube ((C.symm z).1, r • ((C.symm z).2 : V)) = _
    rw [hzY]
  have hTube : (y.1, r • (y.2 : V)) ∈ tube.source := by
    rw [hSrc]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_eq_of_mem_sphere, mul_one]
    exact hrR
  have hMap : ContinuousAt (fun w : Slice m n => ((C.symm w).1, r • ((C.symm w).2 : V))) z :=
    (C.symm.continuousAt hz).fst.prodMk ((continuous_subtype_val.continuousAt.comp (C.symm.continuousAt hz).snd).const_smul r)
  have hCont : ContinuousAt F z := (tube.continuousAt (hzY.symm ▸ hTube)).comp hMap
  have hOver : ∀ᶠ w in 𝓝 z, C.symm w ∈ C'.source :=
    (C.symm.continuousAt hz).eventually (hzY.symm ▸ C'.open_source.eventually_mem hy')
  have hEq : F =ᶠ[𝓝 z] F' ∘ U := hOver.mono fun w hw => by
    rw [hU]
    change tube ((C.symm w).1, r • ((C.symm w).2 : V)) =
      tube ((C'.symm (C' (C.symm w))).1, r • ((C'.symm (C' (C.symm w))).2 : V))
    rw [C'.left_inv hw]
  have hy₀ := (surgerySphereSliceChart_source p q y).mp hy
  have hy₁ := (surgerySphereSliceChart_source p' q' y).mp hy'
  have hUz₀ : firstCoordinateProjection z = surgeryCylinderSphereChart (k := n) q y.2 := rfl
  have hUz₁ : secondCoordinateProjection z = surgeryCylinderSphereChart (k := m) p y.1 := rfl
  have hUd : DifferentiableAt ℝ U z := by
    apply (coordinateProductMap_contDiffAt _ _ _ (n := ∞) ?_ ?_).differentiableAt (by simp)
    · rw [hUz₀]
      exact surgeryCylinderSphereChart_transition_contDiffAt q q' y.2 hy₀.2 hy₁.2
    · rw [hUz₁]
      exact surgeryCylinderSphereChart_transition_contDiffAt p p' y.1 hy₀.1 hy₁.1
  exact coordinateGeodesicSlicePullbackMetric_same_native_tube G x x' F F' U Ψ Ψ' r z
    (hP.symm ▸ hx) (hP.symm ▸ hx') hCont hUd hΨ (hUz.symm ▸ hΨ') hEq hF (hUz.symm ▸ hF')

end

end Uniruledness.AbelianCover
