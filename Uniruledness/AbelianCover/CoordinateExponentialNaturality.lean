import Uniruledness.AbelianCover.CoordinateExponentialMap
import Uniruledness.AbelianCover.CoordinateGeodesicFamilyNaturality

/-! Coordinate compatibility of the exponential at zero initial velocity. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ

/-- Coordinate exponential endpoints with controlled trajectories agree
under the tangent map of an ambient coordinate change. -/
theorem coordinateExponential_eventuallyEq_change_coordinates
    (g : V I → Matrix I I ℝ) (h : V J → Matrix J J ℝ) (f : V I → V J)
    (X : V I × V I → V I) (Y : V J × V J → V J) (x : V I)
    (hX : coordinateGeodesicEndpointsStayNear g X x 1)
    (hY : coordinateGeodesicEndpointsStayNear h Y (f x) 1)
    (hf : ∀ᶠ y in 𝓝 x, (∃ L : V I ≃L[ℝ] V J, HasFDerivAt f (L : V I →L[ℝ] V J) y) ∧
      ContDiffAt ℝ 2 f y)
    (hMetric : g =ᶠ[𝓝 x] coordinateMetricPullback h f)
    (hh : ∀ᶠ y in 𝓝 (f x), (∀ i j, ContDiffAt ℝ 2 (fun w => h w i j) y) ∧ (h y).PosDef) :
    f ∘ X =ᶠ[𝓝 (x, (0 : V I))] Y ∘ coordinateGeodesicPhaseMap f := by
  let Φ := coordinateGeodesicPhaseMap f
  have hΦ₀ : Φ (x, 0) = (f x, 0) := by simp [Φ, coordinateGeodesicPhaseMap]
  have hΦ : Tendsto Φ (𝓝 (x, (0 : V I))) (𝓝 (f x, (0 : V J))) := by
    rw [← hΦ₀]
    exact coordinateGeodesicPhaseMap_continuousAt f (x, 0) hf.self_of_nhds.2
  have hF : Tendsto Prod.fst (𝓝 (x, (0 : V I))) (𝓝 x) := continuous_fst.continuousAt
  have hT : Tendsto (fun z : V I × V I => f z.1) (𝓝 (x, (0 : V I))) (𝓝 (f x)) :=
    hf.self_of_nhds.2.continuousAt.tendsto.comp hF
  have hhSymm : ∀ᶠ y in 𝓝 (f x), ∀ i j, h y i j = h y j i :=
    hh.mono fun y hy i j => by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hy.2.isHermitian.eq j) i
  obtain ⟨κ, U, hU, hLip⟩ := (coordinateGeodesicVectorField_contDiffAt h (f x) 0
    ((Matrix.isUnit_iff_isUnit_det _).mp hh.self_of_nhds.2.isUnit) hh.self_of_nhds.1).exists_lipschitzOnWith
  let W := {z | (∃ L : V I ≃L[ℝ] V J, HasFDerivAt f (L : V I →L[ℝ] V J) z.1) ∧
    ContDiffAt ℝ 2 f z.1 ∧ g =ᶠ[𝓝 z.1] coordinateMetricPullback h f ∧
    (∀ i j, ContDiffAt ℝ 2 (fun w => h w i j) (f z.1)) ∧ (h (f z.1)).PosDef ∧
    (∀ᶠ y in 𝓝 (f z.1), ∀ i j, h y i j = h y j i) ∧ Φ z ∈ U}
  have hW : W ∈ 𝓝 (x, (0 : V I)) := by
    filter_upwards [hF.eventually hf, hF.eventually hMetric.eventuallyEq_nhds, hT.eventually hh,
      hT.eventually (eventually_eventually_nhds.mpr hhSymm), hΦ.eventually hU]
      with z hfz hMz hhz hsz hUz
    exact ⟨hfz.1, hfz.2, hMz, hhz.1, hhz.2, hsz, hUz⟩
  filter_upwards [hX W hW, hΦ.eventually (hY U hU)] with z ⟨α, hα₀, hα₁, hα⟩ ⟨β, hβ₀, hβ₁, hβ⟩
  have hTrans (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (Φ ∘ α) (coordinateGeodesicVectorField h (Φ (α t))) t ∧ Φ (α t) ∈ U := by
    obtain ⟨⟨L, hL⟩, hft, hMetric', hg, hPD, hSymm, hUt⟩ := (hα t ht).2
    exact ⟨coordinateGeodesicPhaseMap_hasDerivAt g h f α t L hL hft
      (fun i j => (hg i j).differentiableAt (by norm_num)) ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit)
      hSymm hMetric' (hα t ht).1, hUt⟩
  have hInit : (Φ ∘ α) 0 = β 0 := by
    change Φ (α 0) = β 0
    rw [hα₀, hβ₀]
  have hEq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => coordinateGeodesicVectorField h)
    (s := fun _ => U) (a := 0) (b := 1) (f := Φ ∘ α) (g := β)
    (fun _ _ => hLip) (fun t ht => (hTrans t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hTrans t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hTrans t (Ico_subset_Icc_self ht)).2)
    (fun t ht => (hβ t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).2) hInit
  have hEnd : f (α 1).1 = (β 1).1 := congrArg Prod.fst (hEq ⟨zero_le_one, le_rfl⟩)
  rw [hα₁, hβ₁] at hEnd
  exact hEnd

/-- The endpoint maps expressed back on the manifold have the same germ
when the initial data and inverse charts are related by a coordinate change. -/
theorem coordinateNormalEndpoint_eventuallyEq_change_coordinates {P M : Type*} [TopologicalSpace P]
    (g : V I → Matrix I I ℝ) (h : V J → Matrix J J ℝ) (f : V I → V J)
    (X : V I × V I → V I) (Y : V J × V J → V J) (x : V I)
    (Q : P → V I × V I) (Q' : P → V J × V J) (p : P) (a : V I → M) (b : V J → M)
    (hQ : Tendsto Q (𝓝 p) (𝓝 (x, (0 : V I))))
    (hQ' : Q' =ᶠ[𝓝 p] coordinateGeodesicPhaseMap f ∘ Q)
    (hCharts : a =ᶠ[𝓝 x] b ∘ f) (hTX : Tendsto X (𝓝 (x, (0 : V I))) (𝓝 x))
    (hX : coordinateGeodesicEndpointsStayNear g X x 1)
    (hY : coordinateGeodesicEndpointsStayNear h Y (f x) 1)
    (hf : ∀ᶠ y in 𝓝 x, (∃ L : V I ≃L[ℝ] V J, HasFDerivAt f (L : V I →L[ℝ] V J) y) ∧
      ContDiffAt ℝ 2 f y)
    (hMetric : g =ᶠ[𝓝 x] coordinateMetricPullback h f)
    (hh : ∀ᶠ y in 𝓝 (f x), (∀ i j, ContDiffAt ℝ 2 (fun w => h w i j) y) ∧ (h y).PosDef) :
    a ∘ X ∘ Q =ᶠ[𝓝 p] b ∘ Y ∘ Q' := by
  have h := coordinateExponential_eventuallyEq_change_coordinates g h f X Y x hX hY hf hMetric hh
  filter_upwards [(hTX.comp hQ).eventually hCharts, hQ.eventually h, hQ'] with z h1 h2 h3
  exact h1.trans ((congrArg b h2).trans (congrArg (b ∘ Y) h3.symm))

end

end Uniruledness.AbelianCover
