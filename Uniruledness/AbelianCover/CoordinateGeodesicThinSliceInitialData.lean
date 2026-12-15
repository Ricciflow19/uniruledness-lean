import Uniruledness.AbelianCover.CoordinateGeodesicThinSliceCurvature

/-! Recovering the limiting thin-slice directions from the initial geodesic data. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J

private theorem fderiv_time_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (s : E → F) (t : ℝ) (x w : E)
    (hf : DifferentiableAt ℝ f (t, x)) (hs : s =ᶠ[𝓝 x] fun y => f (t, y)) :
    fderiv ℝ f (t, x) (0, w) = fderiv ℝ s x w := by
  let L : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E
  have hInc : HasFDerivAt (fun y => (t, y)) L x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h := (hf.hasFDerivAt.comp x hInc).congr_of_eventuallyEq hs
  exact (congrArg (fun T : E →L[ℝ] F => T w) h.fderiv).symm

/-- At the initial slice, angular variation of a base parametrization
vanishes and tangent variation agrees with its base derivative. -/
theorem coordinateGeodesicSliceDifferentials_at_initial_base
    (Ψ : Param I J → V M × V M) (s : V J → V M) (z : Slice I J)
    (hΨ : DifferentiableAt ℝ Ψ (0, z)) (hs : DifferentiableAt ℝ s (secondCoordinateProjection z))
    (hInit : (fun q => s (secondCoordinateProjection q)) =ᶠ[𝓝 z] fun q => (Ψ (0, q)).1) :
    (∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0) ∧
    ∀ j, coordinateGeodesicTangentDifferential Ψ j (0, z) =
      fderiv ℝ s (secondCoordinateProjection z) (Pi.single j 1) := by
  have hS := (hs.hasFDerivAt.comp z (secondCoordinateProjection (I := I) (J := J)).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hS
  constructor
  · intro i
    unfold coordinateGeodesicAngularDifferential
    rw [fderiv_time_slice _ _ _ _ _ hΨ.fst hInit, hS]
    change fderiv ℝ s (secondCoordinateProjection z) (secondCoordinateProjection (Pi.single (.inl i) 1)) = 0
    have hZero : secondCoordinateProjection (Pi.single (.inl i) (1 : ℝ)) = (0 : V J) := by
      funext j
      simp [secondCoordinateProjection]
    rw [hZero, map_zero]
  · intro j
    unfold coordinateGeodesicTangentDifferential
    rw [fderiv_time_slice _ _ _ _ _ hΨ.fst hInit, hS]
    have hBasis : secondCoordinateProjection (I := I) (J := J) (Pi.single (.inr j) (1 : ℝ)) = Pi.single j 1 := by
      funext k
      simp [secondCoordinateProjection, Pi.single_apply]
    exact congrArg (fderiv ℝ s (secondCoordinateProjection z)) hBasis

set_option maxHeartbeats 1300000 in
/-- The normalized angular differential at zero radius is the angular
derivative of the initial velocity field. -/
theorem coordinateGeodesicAngularRadialDerivative_eq_initial_velocity
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (n : Slice I J → V M)
    (z₀ : Slice I J)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ 2 Ψ p)
    (hOde : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀),
      HasDerivAt (fun t => Ψ (t, p.2)) (coordinateGeodesicVectorField g (Ψ p)) p.1)
    (hInit : n =ᶠ[𝓝 z₀] fun z => (Ψ (0, z)).2) :
    ∀ᶠ z in 𝓝 z₀, ∀ i,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) =
        fderiv ℝ n z (Pi.single (.inl i) 1) := by
  let F : Param I J → V M := fun p => (Ψ p).1
  let a : Param I J := (1, 0)
  let vel : Param I J → V M := fun p => (Ψ p).2
  have hRad : (fun p => fderiv ℝ F p a) =ᶠ[𝓝 ((0 : ℝ), z₀)] vel := by
    filter_upwards [hΨ, hOde] with p hp he
    exact coordinateGeodesicPhase_radialDerivative_eq_velocity g Ψ p.1 p.2
      (hp.differentiableAt (by norm_num)) he
  have hIncl : Tendsto (fun z : Slice I J => ((0 : ℝ), z)) (𝓝 z₀) (𝓝 (0, z₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hIncl.eventually hΨ, hIncl.eventually hRad.eventuallyEq_nhds, hInit.eventuallyEq_nhds]
    with z hz hRadz hInitz
  intro i
  let w : Slice I J := Pi.single (.inl i) 1
  let b : Param I J := (0, w)
  have hF : ContDiffAt ℝ 2 F (0, z) := hz.fst
  have hFD : DifferentiableAt ℝ (fderiv ℝ F) (0, z) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hEval (u : Param I J) : fderiv ℝ (fun p => fderiv ℝ F p u) (0, z) =
      (ContinuousLinearMap.apply ℝ (V M) u).comp (fderiv ℝ (fderiv ℝ F) (0, z)) :=
    ((ContinuousLinearMap.apply ℝ (V M) u).hasFDerivAt.comp (0, z) hFD.hasFDerivAt).fderiv
  have hSwap := hF.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_rfl])
  change fderiv ℝ (fun p => fderiv ℝ F p b) (0, z) a = fderiv ℝ n z w
  calc
    _ = fderiv ℝ (fderiv ℝ F) (0, z) a b := congrArg (fun T : Param I J →L[ℝ] V M => T a) (hEval b)
    _ = fderiv ℝ (fderiv ℝ F) (0, z) b a := hSwap a b
    _ = fderiv ℝ (fun p => fderiv ℝ F p a) (0, z) b :=
      (congrArg (fun T : Param I J →L[ℝ] V M => T b) (hEval a)).symm
    _ = fderiv ℝ vel (0, z) (0, w) := congrArg (fun T : Param I J →L[ℝ] V M => T b) hRadz.fderiv_eq
    _ = fderiv ℝ n z w := fderiv_time_slice vel n 0 z w (hz.snd.differentiableAt (by norm_num)) hInitz

end

end Uniruledness.AbelianCover
