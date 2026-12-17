import Uniruledness.AbelianCover.CoordinateGeodesicFlow
import Uniruledness.AbelianCover.SmoothLocalODE

/-! Smooth dependence of local coordinate geodesics on their initial data. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V (I : Type*) := I → ℝ

/-- Smooth metric coefficients give a smooth coordinate geodesic vector
field near every phase point over a nonsingular value of the metric. -/
theorem coordinateGeodesicVectorField_eventually_contDiffAt
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x u : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∀ᶠ p in 𝓝 (x, u), ContDiffAt ℝ ∞ (coordinateGeodesicVectorField g) p := by
  have hC (i j : I) : ContDiffAt ℝ ∞ (fun y => g y i j) x :=
    (hg i j x hx).contDiffAt (hU.mem_nhds hx)
  have hNearDet : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (coordinateMatrixDet_contDiffAt hC).continuousAt.eventually
      (isOpen_compl_singleton.eventually_mem (isUnit_iff_ne_zero.mp hDet))
  have hFst : Tendsto (Prod.fst : V I × V I → V I) (𝓝 (x, u)) (𝓝 x) := continuous_fst.continuousAt
  filter_upwards [hFst.eventually (hU.mem_nhds hx), hFst.eventually hNearDet] with p hp hP
  apply coordinateGeodesicVectorField_contDiffAt_of_succ g p.1 p.2 (isUnit_iff_ne_zero.mpr hP)
  intro i j
  simpa using (hg i j p.1 hp).contDiffAt (hU.mem_nhds hp)

/-- The position-velocity curves for a smooth nonsingular coordinate metric
depend smoothly on their initial data in the uniform norm on a short interval. -/
theorem coordinateGeodesicVectorField_exists_smooth_curve_family
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x u : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∃ (r : ℝ) (hr : 0 < r) (γ : (V I × V I) → C(Icc (-r) r, V I × V I)),
      ContDiffAt ℝ ∞ γ (x, u) ∧
      ∀ᶠ p in 𝓝 (x, u) ×ˢ 𝓝 (0 : ℝ),
        γ p.1 (projIcc (-r) r (by linarith) 0) = p.1 ∧
        HasDerivAt (fun s => γ p.1 (projIcc (-r) r (by linarith) s))
          (coordinateGeodesicVectorField g (γ p.1 (projIcc (-r) r (by linarith) p.2))) p.2 :=
  exists_contDiffAt_local_ode_curve_family _ _
    (coordinateGeodesicVectorField_eventually_contDiffAt g hU x u hx hDet hg)

/-- The coordinate geodesic flow is jointly smooth near the initial position,
initial velocity, and time zero. -/
theorem coordinateGeodesicVectorField_exists_joint_flow_eventually_contDiffAt
    (g : V I → Matrix I I ℝ) {U : Set (V I)} (hU : IsOpen U)
    (x u : V I) (hx : x ∈ U) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) :
    ∃ φ : (V I × V I) × ℝ → V I × V I, (∀ᶠ p in 𝓝 ((x, u), 0), ContDiffAt ℝ ∞ φ p) ∧
      ∀ᶠ p in 𝓝 (x, u) ×ˢ 𝓝 (0 : ℝ), φ (p.1, 0) = p.1 ∧
        HasDerivAt (fun s => φ (p.1, s)) (coordinateGeodesicVectorField g (φ p)) p.2 :=
  exists_local_ode_joint_flow_eventually_contDiffAt _ _
    (coordinateGeodesicVectorField_eventually_contDiffAt g hU x u hx hDet hg)

end

end Uniruledness.AbelianCover
