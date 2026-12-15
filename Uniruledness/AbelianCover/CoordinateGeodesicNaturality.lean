import Uniruledness.AbelianCover.CoordinateMetricGerms
import Uniruledness.AbelianCover.CoordinatePullbackConnection

/-! Covariance and local uniqueness of the geodesic flow under a change of coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (L : Type*) := L → ℝ

omit [DecidableEq I] in
private def connectionContraction (Γ : I → I → I → ℝ) (w : V I) : V I →ₗ[ℝ] V I where
  toFun v := coordinateConnectionMatrix Γ v *ᵥ w
  map_add' u v := by
    have h : coordinateConnectionMatrix Γ (u + v) =
        coordinateConnectionMatrix Γ u + coordinateConnectionMatrix Γ v := by
      ext i j
      simp only [coordinateConnectionMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib]
    rw [h, Matrix.add_mulVec]
  map_smul' a v := by
    have h : coordinateConnectionMatrix Γ (a • v) = a • coordinateConnectionMatrix Γ v := by
      ext i j
      simp only [coordinateConnectionMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    rw [h, Matrix.smul_mulVec, RingHom.id_apply]

/-- The Hessian correction to the Christoffel symbol transformation,
evaluated on arbitrary vectors. -/
theorem coordinateConnectionContract_pullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x u w : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (f x)) (hG : IsUnit (g (f x)).det)
    (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ i j, g y i j = g y j i) :
    L (coordinateConnectionMatrix (coordinateChristoffel (coordinateMetricPullback g f) x) u *ᵥ w) =
      fderiv ℝ (fderiv ℝ f) x u w + coordinateConnectionMatrix (coordinateChristoffel g (f x)) (L u) *ᵥ L w := by
  let Γ := coordinateChristoffel (coordinateMetricPullback g f) x
  let Γ' := coordinateChristoffel g (f x)
  let H := fderiv ℝ (fderiv ℝ f) x
  let P := L.toLinearMap.comp (connectionContraction Γ w)
  let Q := ((ContinuousLinearMap.apply ℝ (V J) w).comp H).toLinearMap +
    (connectionContraction Γ' (L w)).comp L.toLinearMap
  have hPQ : P = Q := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    simp only [Pi.basisFun_apply]
    have h := congrArg (fun A : Matrix J I ℝ => A *ᵥ w)
      (coordinateConnectionMatrix_pullback g f x L hL hf hg hG hSymm i)
    have h' : L (coordinateConnectionMatrix Γ (Pi.single i 1) *ᵥ w) =
        H (Pi.single i 1) w + coordinateConnectionMatrix Γ' (L (Pi.single i 1)) *ᵥ L w := by
      simpa only [Γ, Γ', H, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, coordinateJacobianMatrix_mulVec,
        LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, hL.fderiv, ContinuousLinearEquiv.coe_coe] using h
    exact h'
  exact congrArg (fun R : V I →ₗ[ℝ] V J => R u) hPQ

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- On position and velocity pairs, a coordinate change acts by its tangent map. -/
def coordinateGeodesicPhaseMap (f : V I → V J) (z : V I × V I) : V J × V J :=
  (f z.1, fderiv ℝ f z.1 z.2)

/-- Transforming both coordinates and velocities carries a geodesic
trajectory to a geodesic trajectory when the coordinate metrics agree. -/
theorem coordinateGeodesicPhaseMap_hasDerivAt (g : V I → Matrix I I ℝ) (h : V J → Matrix J J ℝ)
    (f : V I → V J) (z : ℝ → V I × V I) (t : ℝ)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) (z t).1)
    (hf : ContDiffAt ℝ 2 f (z t).1)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (f (z t).1)) (hDet : IsUnit (h (f (z t).1)).det)
    (hSymm : ∀ᶠ y in 𝓝 (f (z t).1), ∀ i j, h y i j = h y j i)
    (hMetric : g =ᶠ[𝓝 (z t).1] coordinateMetricPullback h f)
    (hz : HasDerivAt z (coordinateGeodesicVectorField g (z t)) t) :
    HasDerivAt (coordinateGeodesicPhaseMap f ∘ z)
      (coordinateGeodesicVectorField h (coordinateGeodesicPhaseMap f (z t))) t := by
  let x := fun s => (z s).1
  let v := fun s => (z s).2
  let C := coordinateConnectionMatrix (coordinateChristoffel g (x t))
  let C' := coordinateConnectionMatrix (coordinateChristoffel h (f (x t)))
  let D := fderiv ℝ f
  have hx : HasDerivAt x (v t) t := hz.fst
  have hv : HasDerivAt v (-(C (v t) *ᵥ v t)) t := hz.snd
  have hD : DifferentiableAt ℝ D (x t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDx : HasDerivAt (D ∘ x) (fderiv ℝ D (x t) (v t)) t := hD.hasFDerivAt.comp_hasDerivAt t hx
  have hCov := coordinateConnectionContract_pullback h f (x t) (v t) (v t) L hL hf hh hDet hSymm
  rw [← coordinateChristoffel_congr hMetric] at hCov
  have hAcc : fderiv ℝ D (x t) (v t) (v t) + D (x t) (-(C (v t) *ᵥ v t)) =
      -(C' (D (x t) (v t)) *ᵥ D (x t) (v t)) := by
    rw [show D (x t) = (L : V I →L[ℝ] V J) from hL.fderiv, map_neg]
    change _ - L (C (v t) *ᵥ v t) = -(C' (L (v t)) *ᵥ L (v t))
    change L (C (v t) *ᵥ v t) = _ at hCov
    rw [hCov, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hF : HasDerivAt (f ∘ x) (D (x t) (v t)) t := by
    rw [show D (x t) = (L : V I →L[ℝ] V J) from hL.fderiv]
    exact hL.comp_hasDerivAt t hx
  have hVel : HasDerivAt (fun s => D (x s) (v s)) (-(C' (D (x t) (v t)) *ᵥ D (x t) (v t))) t := by
    rw [← hAcc]
    exact hDx.clm_apply hv
  exact hF.prodMk hVel

/-- Two local geodesics in overlapping charts agree after transforming
their initial positions and velocities by the transition map. -/
theorem coordinateGeodesicPhaseMap_eventuallyEq (g : V I → Matrix I I ℝ) (h : V J → Matrix J J ℝ)
    (f : V I → V J) (z : ℝ → V I × V I) (w : ℝ → V J × V J) (t₀ : ℝ)
    (hInit : coordinateGeodesicPhaseMap f (z t₀) = w t₀)
    (hz : ∀ᶠ t in 𝓝 t₀, HasDerivAt z (coordinateGeodesicVectorField g (z t)) t)
    (hw : ∀ᶠ t in 𝓝 t₀, HasDerivAt w (coordinateGeodesicVectorField h (w t)) t)
    (hf : ∀ᶠ x in 𝓝 (z t₀).1, (∃ L : V I ≃L[ℝ] V J, HasFDerivAt f (L : V I →L[ℝ] V J) x) ∧
      ContDiffAt ℝ 2 f x)
    (hMetric : g =ᶠ[𝓝 (z t₀).1] coordinateMetricPullback h f)
    (hh : ∀ᶠ y in 𝓝 (w t₀).1, (∀ i j, ContDiffAt ℝ 2 (fun x => h x i j) y) ∧ (h y).PosDef) :
    coordinateGeodesicPhaseMap f ∘ z =ᶠ[𝓝 t₀] w := by
  let Z := coordinateGeodesicPhaseMap f ∘ z
  have hCont : Tendsto (fun t => (z t).1) (𝓝 t₀) (𝓝 (z t₀).1) := hz.self_of_nhds.continuousAt.fst
  have hPos : (w t₀).1 = f (z t₀).1 := by rw [← hInit]; rfl
  have ht : Tendsto (fun t => f (z t).1) (𝓝 t₀) (𝓝 (w t₀).1) := by
    rw [hPos]
    exact hf.self_of_nhds.2.continuousAt.tendsto.comp hCont
  have hhSymm : ∀ᶠ y in 𝓝 (w t₀).1, ∀ i j, h y i j = h y j i :=
    hh.mono fun y hy i j => by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hy.2.isHermitian.eq j) i
  have hZ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Z (coordinateGeodesicVectorField h (Z t)) t := by
    filter_upwards [hCont.eventually hf, hCont.eventually hMetric.eventuallyEq_nhds, ht.eventually hh,
      ht.eventually (eventually_eventually_nhds.mpr hhSymm), hz] with t ⟨⟨L, hL⟩, hf'⟩ hMetric' h' hSymm' hz'
    exact coordinateGeodesicPhaseMap_hasDerivAt g h f z t L hL hf'
      (fun i j => (h'.1 i j).differentiableAt (by norm_num))
      ((Matrix.isUnit_iff_isUnit_det _).mp h'.2.isUnit) hSymm' hMetric' hz'
  have hLip := coordinateGeodesicVectorField_contDiffAt h (w t₀).1 (w t₀).2
    ((Matrix.isUnit_iff_isUnit_det _).mp hh.self_of_nhds.2.isUnit) hh.self_of_nhds.1
  obtain ⟨K, U, hU, hKU⟩ := hLip.exists_lipschitzOnWith
  have hUZ : ∀ᶠ t in 𝓝 t₀, Z t ∈ U :=
    hZ.self_of_nhds.continuousAt.tendsto.eventually (by rwa [show Z t₀ = w t₀ from hInit])
  have hUw : ∀ᶠ t in 𝓝 t₀, w t ∈ U := hw.self_of_nhds.continuousAt.tendsto.eventually hU
  exact ODE_solution_unique_of_eventually (v := fun _ => coordinateGeodesicVectorField h)
    (s := fun _ => U) (Eventually.of_forall fun _ => hKU) (hZ.and hUZ) (hw.and hUw) hInit

end

end Uniruledness.AbelianCover
