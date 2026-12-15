import Uniruledness.AbelianCover.CoordinateGeodesicNaturality

/-! Uniform coordinate compatibility of local geodesic families. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

/-- Continuous families of solutions to a locally Lipschitz autonomous ODE
agree on a common neighborhood of a matching family of initial values. -/
theorem odeSolutionFamily_eventuallyEq
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (F G : P × ℝ → E) (p₀ : P) (t₀ : ℝ)
    (hF : ContinuousAt F (p₀, t₀)) (hG : ContinuousAt G (p₀, t₀))
    (hInit : ∀ᶠ p in 𝓝 p₀, F (p, t₀) = G (p, t₀))
    (hLocal : ContDiffAt ℝ 1 v (G (p₀, t₀)))
    (hOdeF : ∀ᶠ y in 𝓝 (p₀, t₀), HasDerivAt (fun t => F (y.1, t)) (v (F y)) y.2)
    (hOdeG : ∀ᶠ y in 𝓝 (p₀, t₀), HasDerivAt (fun t => G (y.1, t)) (v (G y)) y.2) :
    F =ᶠ[𝓝 (p₀, t₀)] G := by
  obtain ⟨K, U, hU, hLip⟩ := hLocal.exists_lipschitzOnWith
  have hFU : ∀ᶠ y in 𝓝 (p₀, t₀), F y ∈ U :=
    hF.tendsto.eventually (by rwa [hInit.self_of_nhds])
  have hGU : ∀ᶠ y in 𝓝 (p₀, t₀), G y ∈ U := hG.tendsto.eventually hU
  have hNear := (hOdeF.and hFU).and (hOdeG.and hGU)
  rw [nhds_prod_eq] at hNear ⊢
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp hNear
  obtain ⟨a, b, ht₀, hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  refine eventually_prod_iff.mpr ⟨fun p => A p ∧ F (p, t₀) = G (p, t₀), hA.and hInit,
    fun t => t ∈ Ioo a b, Ioo_mem_nhds ht₀.1 ht₀.2, ?_⟩
  intro p hp t ht
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => U)
    (f := fun u => F (p, u)) (g := fun u => G (p, u))
    (fun _ _ => hLip) ht₀ (fun u hu => (hAB hp.1 (hSub hu)).1)
    (fun u hu => (hAB hp.1 (hSub hu)).2) hp.2 ht

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (L : Type*) := L → ℝ

omit [DecidableEq I] [DecidableEq J] in
theorem coordinateGeodesicPhaseMap_continuousAt
    (f : V I → V J) (z : V I × V I) (hf : ContDiffAt ℝ 2 f z.1) :
    ContinuousAt (coordinateGeodesicPhaseMap f) z :=
  (hf.continuousAt.comp continuousAt_fst).prodMk
    (((hf.fderiv_right (m := 1) (by norm_num)).continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd)

/-- Geodesic flow commutes with coordinate change on one neighborhood in the
product of the initial parameter space and the time interval. -/
theorem coordinateGeodesicPhaseMap_family_eventuallyEq {P : Type*} [TopologicalSpace P]
    (g : V I → Matrix I I ℝ) (h : V J → Matrix J J ℝ)
    (f : V I → V J) (Z : P × ℝ → V I × V I) (W : P × ℝ → V J × V J) (p₀ : P) (t₀ : ℝ)
    (hZ : ContinuousAt Z (p₀, t₀)) (hW : ContinuousAt W (p₀, t₀))
    (hInit : ∀ᶠ p in 𝓝 p₀, coordinateGeodesicPhaseMap f (Z (p, t₀)) = W (p, t₀))
    (hOdeZ : ∀ᶠ y in 𝓝 (p₀, t₀),
      HasDerivAt (fun t => Z (y.1, t)) (coordinateGeodesicVectorField g (Z y)) y.2)
    (hOdeW : ∀ᶠ y in 𝓝 (p₀, t₀),
      HasDerivAt (fun t => W (y.1, t)) (coordinateGeodesicVectorField h (W y)) y.2)
    (hf : ∀ᶠ x in 𝓝 (Z (p₀, t₀)).1, (∃ L : V I ≃L[ℝ] V J, HasFDerivAt f (L : V I →L[ℝ] V J) x) ∧
      ContDiffAt ℝ 2 f x)
    (hMetric : g =ᶠ[𝓝 (Z (p₀, t₀)).1] coordinateMetricPullback h f)
    (hh : ∀ᶠ y in 𝓝 (W (p₀, t₀)).1, (∀ i j, ContDiffAt ℝ 2 (fun x => h x i j) y) ∧ (h y).PosDef) :
    coordinateGeodesicPhaseMap f ∘ Z =ᶠ[𝓝 (p₀, t₀)] W := by
  let F := coordinateGeodesicPhaseMap f ∘ Z
  have hF : ContinuousAt F (p₀, t₀) :=
    (coordinateGeodesicPhaseMap_continuousAt f _ hf.self_of_nhds.2).comp hZ
  have hW₀ : (W (p₀, t₀)).1 = f (Z (p₀, t₀)).1 := congrArg Prod.fst hInit.self_of_nhds.symm
  have hPos : Tendsto (fun z => f (Z z).1) (𝓝 (p₀, t₀)) (𝓝 (W (p₀, t₀)).1) := by
    rw [hW₀]
    exact hF.fst
  have hhSymm : ∀ᶠ y in 𝓝 (W (p₀, t₀)).1, ∀ i j, h y i j = h y j i :=
    hh.mono fun y hy i j => by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hy.2.isHermitian.eq j) i
  have hOdeF : ∀ᶠ y in 𝓝 (p₀, t₀),
      HasDerivAt (fun t => F (y.1, t)) (coordinateGeodesicVectorField h (F y)) y.2 := by
    filter_upwards [hZ.fst.tendsto.eventually hf, hZ.fst.tendsto.eventually hMetric.eventuallyEq_nhds,
      hPos.eventually hh, hPos.eventually (eventually_eventually_nhds.mpr hhSymm), hOdeZ]
      with y ⟨⟨L, hL⟩, hf'⟩ hMetric' hy hSymm hOde
    exact coordinateGeodesicPhaseMap_hasDerivAt g h f (fun t => Z (y.1, t)) y.2 L hL hf'
      (fun i j => (hy.1 i j).differentiableAt (by norm_num)) ((Matrix.isUnit_iff_isUnit_det _).mp hy.2.isUnit)
      hSymm hMetric' hOde
  exact odeSolutionFamily_eventuallyEq _ F W p₀ t₀ hF hW hInit
    (coordinateGeodesicVectorField_contDiffAt h (W (p₀, t₀)).1 (W (p₀, t₀)).2
      ((Matrix.isUnit_iff_isUnit_det _).mp hh.self_of_nhds.2.isUnit) hh.self_of_nhds.1)
    hOdeF hOdeW

end

end Uniruledness.AbelianCover
