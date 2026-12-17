import Uniruledness.AbelianCover.CoordinateGeodesicInitialData
import Uniruledness.AbelianCover.CoordinateGaussVariation

/-! The Gauss lemma applied to the position projection of a geodesic flow. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup P] [NormedSpace ℝ P]

private abbrev V (I : Type*) := I → ℝ

private theorem hasDerivAt_time_parameter (t : ℝ) (p : P) :
    HasDerivAt (fun s => (s, p)) ((1 : ℝ), (0 : P)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t p)

/-- For position-velocity solutions the time derivative of the position
variation is exactly the velocity component. -/
theorem coordinateGeodesicPhase_radialDerivative_eq_velocity (g : V I → Matrix I I ℝ)
    (Ψ : ℝ × P → V I × V I) (t : ℝ) (p : P)
    (hΨ : DifferentiableAt ℝ Ψ (t, p))
    (hOde : HasDerivAt (fun s => Ψ (s, p)) (coordinateGeodesicVectorField g (Ψ (t, p))) t) :
    fderiv ℝ (fun q => (Ψ q).1) (t, p) (1, 0) = (Ψ (t, p)).2 := by
  have hF : DifferentiableAt ℝ (fun q => (Ψ q).1) (t, p) := hΨ.fst
  have hLeft := hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time_parameter t p)
  have hRight := (ContinuousLinearMap.fst ℝ (V I) (V I)).hasFDerivAt.comp_hasDerivAt t hOde
  exact hLeft.deriv.symm.trans hRight.deriv

/-- A smooth family solving the first-order coordinate geodesic equation
has vanishing covariant acceleration in its time direction. -/
theorem coordinateGeodesicPhase_radialCovariantDerivative_zero (g : V I → Matrix I I ℝ)
    (Ψ : ℝ × P → V I × V I) (t : ℝ) (p : P)
    (hOde : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 Ψ (s, p) ∧
      HasDerivAt (fun u => Ψ (u, p)) (coordinateGeodesicVectorField g (Ψ (s, p))) s) :
    coordinateVariationCovariantDerivative g (fun q => (Ψ q).1) (t, p) (1, 0) (1, 0) = 0 := by
  let F : ℝ × P → V I := fun q => (Ψ q).1
  let a : ℝ × P := (1, 0)
  have hF : ContDiffAt ℝ 2 F (t, p) := hOde.self_of_nhds.1.fst
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (t, p) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTime := hD.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time_parameter t p)
  have hSecond : HasDerivAt (fun u => fderiv ℝ F (u, p) a)
      (fderiv ℝ (fderiv ℝ F) (t, p) a a) t := by
    simpa only [Function.comp_def, map_zero, add_zero] using hTime.clm_apply (hasDerivAt_const t a)
  have hRadial : (fun u => fderiv ℝ F (u, p) a) =ᶠ[𝓝 t] fun u => (Ψ (u, p)).2 :=
    hOde.mono fun u hu => coordinateGeodesicPhase_radialDerivative_eq_velocity g Ψ u p
      (hu.1.differentiableAt (by norm_num)) hu.2
  have hAccel := (ContinuousLinearMap.snd ℝ (V I) (V I)).hasFDerivAt.comp_hasDerivAt t hOde.self_of_nhds.2
  have hAcc : fderiv ℝ (fderiv ℝ F) (t, p) a a =
      -(coordinateConnectionMatrix (coordinateChristoffel g (F (t, p))) (Ψ (t, p)).2 *ᵥ (Ψ (t, p)).2) :=
    hSecond.deriv.symm.trans (hAccel.congr_of_eventuallyEq hRadial).deriv
  change coordinateVariationCovariantDerivative g F (t, p) a a = 0
  unfold coordinateVariationCovariantDerivative
  have hVel : fderiv ℝ F (t, p) a = (Ψ (t, p)).2 := hRadial.self_of_nhds
  rw [hAcc, hVel, neg_add_cancel]

/-- In a smooth position-velocity family with equal initial speeds and
initial orthogonality, the position pullback has unit radial coefficient
when the initial speed is one and vanishing radial mixed coefficients. -/
theorem coordinateGeodesicPhase_gauss_on_interval (g : V I → Matrix I I ℝ)
    (Ψ : ℝ × P → V I × V I) {l r t₀ κ : ℝ} (ht₀ : t₀ ∈ Ioo l r)
    {U : Set P} (hU : IsOpen U)
    (hΨ : ∀ t ∈ Ioo l r, ∀ p ∈ U, ContDiffAt ℝ 2 Ψ (t, p))
    (hOde : ∀ t ∈ Ioo l r, ∀ p ∈ U,
      HasDerivAt (fun u => Ψ (u, p)) (coordinateGeodesicVectorField g (Ψ (t, p))) t)
    (hg : ∀ t ∈ Ioo l r, ∀ p ∈ U, ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (Ψ (t, p)).1)
    (hDet : ∀ t ∈ Ioo l r, ∀ p ∈ U, IsUnit (g (Ψ (t, p)).1).det)
    (hSymm : ∀ t ∈ Ioo l r, ∀ p ∈ U, ∀ᶠ x in 𝓝 (Ψ (t, p)).1, ∀ i j, g x i j = g x j i)
    (hInitialSpeed : ∀ p ∈ U, coordinateVariationMetricPair g (fun q => (Ψ q).1) (t₀, p) (1, 0) (1, 0) = κ)
    (hInitialOrthogonal : ∀ p ∈ U, ∀ w : P,
      coordinateVariationMetricPair g (fun q => (Ψ q).1) (t₀, p) (1, 0) (0, w) = 0) :
    ∀ t ∈ Ioo l r, ∀ p ∈ U,
      coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p) (1, 0) (1, 0) = κ ∧
      ∀ w : P, coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p) (1, 0) (0, w) = 0 :=
  coordinateGaussVariation_on_interval g (fun q => (Ψ q).1) ht₀ hU
    (fun t ht p hp => (hΨ t ht p hp).fst) hg hDet hSymm
    (fun t ht p hp => coordinateGeodesicPhase_radialCovariantDerivative_zero g Ψ t p
      ((show ∀ᶠ u in 𝓝 t, u ∈ Ioo l r from isOpen_Ioo.mem_nhds ht).mono
        fun u hu => ⟨hΨ u hu p hp, hOde u hu p hp⟩))
    hInitialSpeed hInitialOrthogonal

private theorem coordinateGeodesicPhase_tangentDerivative_eq_initial_position
    (Ψ : ℝ × P → V I × V I) (s : P → V I) (t₀ : ℝ) (p w : P)
    (hΨ : DifferentiableAt ℝ Ψ (t₀, p))
    (hInit : (fun q => s q) =ᶠ[𝓝 p] fun q => (Ψ (t₀, q)).1) :
    fderiv ℝ (fun q => (Ψ q).1) (t₀, p) (0, w) = fderiv ℝ s p w := by
  let L : P →L[ℝ] (ℝ × P) := (0 : P →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ P)
  have hIncl : HasFDerivAt (fun q => (t₀, q)) L p :=
    (hasFDerivAt_const t₀ p).prodMk (hasFDerivAt_id p)
  have hS := hΨ.fst.hasFDerivAt.comp p hIncl
  exact (congrArg (fun T : P →L[ℝ] V I => T w) (hS.congr_of_eventuallyEq hInit).fderiv).symm

/-- Unit normal initial velocities produce a position pullback in which the
radial direction has length one and is orthogonal to every slice direction. -/
theorem coordinateGeodesicPhase_gauss_of_unit_normal_initial (g : V I → Matrix I I ℝ)
    (Ψ : ℝ × P → V I × V I) (s n : P → V I) {l r t₀ : ℝ} (ht₀ : t₀ ∈ Ioo l r)
    {U : Set P} (hU : IsOpen U)
    (hΨ : ∀ t ∈ Ioo l r, ∀ p ∈ U, ContDiffAt ℝ 2 Ψ (t, p))
    (hOde : ∀ t ∈ Ioo l r, ∀ p ∈ U,
      HasDerivAt (fun u => Ψ (u, p)) (coordinateGeodesicVectorField g (Ψ (t, p))) t)
    (hg : ∀ t ∈ Ioo l r, ∀ p ∈ U, ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (Ψ (t, p)).1)
    (hDet : ∀ t ∈ Ioo l r, ∀ p ∈ U, IsUnit (g (Ψ (t, p)).1).det)
    (hSymm : ∀ t ∈ Ioo l r, ∀ p ∈ U, ∀ᶠ x in 𝓝 (Ψ (t, p)).1, ∀ i j, g x i j = g x j i)
    (hInit : ∀ p ∈ U, Ψ (t₀, p) = (s p, n p))
    (hNormal : ∀ p ∈ U, n p ⬝ᵥ (g (s p) *ᵥ n p) = 1 ∧
      ∀ w : P, n p ⬝ᵥ (g (s p) *ᵥ fderiv ℝ s p w) = 0) :
    ∀ t ∈ Ioo l r, ∀ p ∈ U,
      coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p) (1, 0) (1, 0) = 1 ∧
      ∀ w : P, coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p) (1, 0) (0, w) = 0 := by
  have hRadial (p : P) (hp : p ∈ U) : fderiv ℝ (fun q => (Ψ q).1) (t₀, p) (1, 0) = n p := by
    rw [coordinateGeodesicPhase_radialDerivative_eq_velocity g Ψ t₀ p
      ((hΨ t₀ ht₀ p hp).differentiableAt (by norm_num)) (hOde t₀ ht₀ p hp), hInit p hp]
  apply coordinateGeodesicPhase_gauss_on_interval g Ψ ht₀ hU hΨ hOde hg hDet hSymm
  · intro p hp
    simpa only [coordinateVariationMetricPair, hRadial p hp, hInit p hp, Prod.fst] using (hNormal p hp).1
  · intro p hp w
    have hs := coordinateGeodesicPhase_tangentDerivative_eq_initial_position Ψ s t₀ p w
      ((hΨ t₀ ht₀ p hp).differentiableAt (by norm_num))
      ((hU.eventually_mem hp).mono fun q hq => (congrArg Prod.fst (hInit q hq)).symm)
    simpa only [coordinateVariationMetricPair, hRadial p hp, hs, hInit p hp, Prod.fst] using (hNormal p hp).2 w

end

end Uniruledness.AbelianCover
