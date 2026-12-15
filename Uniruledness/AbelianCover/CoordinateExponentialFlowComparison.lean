import Uniruledness.AbelianCover.CoordinateExponentialMap

/-! Compatibility of the normal exponential with unit-speed collar curves. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ
private abbrev Phase := V (I := I) × V (I := I)

/-- A continuous family of initial positions and velocities can be
followed for short time by rescaling its velocities in the exponential. -/
theorem coordinateExponential_eventuallyEq_shortTimeVariation {P : Type*} [TopologicalSpace P]
    (g : V (I := I) → Matrix I I ℝ) (X : Phase (I := I) → V (I := I))
    (F : P × ℝ → Phase (I := I)) (Q : P → Phase (I := I)) (p₀ : P)
    (hX : coordinateGeodesicEndpointsStayNear g X (Q p₀).1 1) (hF : ContinuousAt F (p₀, 0))
    (hQ : ContinuousAt Q p₀) (hInit : ∀ᶠ z in 𝓝 p₀, F (z, 0) = Q z)
    (hFlow : ∀ᶠ p in 𝓝 (p₀, (0 : ℝ)),
      HasDerivAt (fun s => F (p.1, s)) (coordinateGeodesicVectorField g (F p)) p.2)
    (hDet : IsUnit (g (Q p₀).1).det) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) (Q p₀).1) :
    (fun p : P × ℝ => X ((Q p.1).1, p.2 • (Q p.1).2)) =ᶠ[𝓝 (p₀, (0 : ℝ))] fun p => (F p).1 := by
  let x := (Q p₀).1
  let z₀ : P × ℝ := (p₀, 0)
  let W (p : P × ℝ) := ((Q p.1).1, p.2 • (Q p.1).2)
  let S (p : P × ℝ) (t : ℝ) : Phase (I := I) :=
    ((F (p.1, p.2 * t)).1, p.2 • (F (p.1, p.2 * t)).2)
  obtain ⟨K, U, hU, hLip⟩ := (coordinateGeodesicVectorField_contDiffAt g x 0 hDet hg).exists_lipschitzOnWith
  have hW : Tendsto W (𝓝 z₀) (𝓝 (x, (0 : V (I := I)))) := by
    have hQ' : ContinuousAt (Q ∘ Prod.fst : P × ℝ → Phase (I := I)) z₀ := hQ.comp continuousAt_fst
    have hCont : ContinuousAt W z₀ := hQ'.fst.prodMk (continuousAt_snd.smul hQ'.snd)
    simpa only [W, x, z₀, zero_smul] using hCont.tendsto
  have hFamily : ∀ᶠ p in 𝓝 z₀, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (S p) (coordinateGeodesicVectorField g (S p t)) t ∧ S p t ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    let T (q : (P × ℝ) × ℝ) := (q.1.1, q.1.2 * q.2)
    have hT : Tendsto T (𝓝 (z₀, t)) (𝓝 z₀) := by
      have hC : Continuous T := continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd)
      simpa only [T, z₀, zero_mul] using hC.continuousAt.tendsto (x := (z₀, t))
    have hFT : ContinuousAt (F ∘ T) (z₀, t) :=
      hF.comp_of_eq (continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd)).continuousAt
        (by simp [T, z₀])
    have hSC : ContinuousAt (fun q => S q.1 q.2) (z₀, t) :=
      hFT.fst.prodMk (continuousAt_fst.snd.smul hFT.snd)
    have hS₀ : S z₀ t = (x, (0 : V (I := I))) := by simp [S, x, z₀, hInit.self_of_nhds]
    have hSU : ∀ᶠ q in 𝓝 (z₀, t), S q.1 q.2 ∈ U :=
      hSC.eventually (by change U ∈ 𝓝 (S z₀ t); rwa [hS₀])
    filter_upwards [hT.eventually hFlow, hSU] with q hO hq
    exact ⟨coordinateGeodesic_hasDerivAt_rescale g q.1.2 (fun s => F (q.1.1, s)) q.2 hO, hq⟩
  have hSInit : ∀ᶠ p in 𝓝 z₀, S p 0 = W p := by
    have hP : Tendsto Prod.fst (𝓝 z₀) (𝓝 p₀) := continuous_fst.continuousAt
    filter_upwards [hP.eventually hInit] with p hp
    simp [S, W, hp]
  filter_upwards [hW.eventually (hX U hU), hFamily, hSInit] with p ⟨α, hα₀, hα₁, hα⟩ hS hS₀
  have hEq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => coordinateGeodesicVectorField g)
    (s := fun _ => U) (a := 0) (b := 1) (f := α) (g := S p)
    (fun _ _ => hLip) (fun t ht => (hα t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).2)
    (fun t ht => (hS t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hS t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hS t (Ico_subset_Icc_self ht)).2) (hα₀.trans hS₀.symm)
  rw [← hα₁]
  simpa only [S, mul_one] using congrArg Prod.fst (hEq ⟨zero_le_one, le_rfl⟩)

/-- Following a nearby geodesic for a short time is equivalent to
rescaling the initial velocity and applying the exponential. The equality
holds jointly in the initial position, velocity, and time. -/
theorem coordinateExponential_eventuallyEq_shortTimeFamily
    (g : V (I := I) → Matrix I I ℝ) (X : Phase (I := I) → V (I := I))
    (F : Phase (I := I) × ℝ → Phase (I := I)) (x u : V (I := I))
    (hX : coordinateGeodesicEndpointsStayNear g X x 1) (hF : ContinuousAt F ((x, u), 0))
    (hInit : ∀ᶠ z in 𝓝 (x, u), F (z, 0) = z)
    (hFlow : ∀ᶠ p in 𝓝 ((x, u), (0 : ℝ)),
      HasDerivAt (fun s => F (p.1, s)) (coordinateGeodesicVectorField g (F p)) p.2)
    (hDet : IsUnit (g x).det) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) :
    (fun p : Phase (I := I) × ℝ => X (p.1.1, p.2 • p.1.2)) =ᶠ[𝓝 ((x, u), (0 : ℝ))] fun p => (F p).1 :=
  coordinateExponential_eventuallyEq_shortTimeVariation g X F id (x, u) hX hF continuousAt_id hInit hFlow hDet hg

end

end Uniruledness.AbelianCover
