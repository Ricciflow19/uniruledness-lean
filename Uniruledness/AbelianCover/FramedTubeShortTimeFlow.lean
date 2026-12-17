import Uniruledness.AbelianCover.CoordinateExponentialFlowComparison
import Uniruledness.AbelianCover.CompactSurgerySphereCharts

/-! Identify short-time sphere geodesics with a normalized framed tube. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M] [ChartedSpace (I → ℝ) M]

set_option maxHeartbeats 2100000 in
/-- The position of a short-time geodesic with unit normal initial
velocity is the normalized normal endpoint along that same ray in the
framed tube. The equality holds jointly in time and both sphere variables. -/
theorem framedTube_shortTimeFlow_position
    (g : (I → ℝ) → Matrix I I ℝ) (X : (I → ℝ) × (I → ℝ) → I → ℝ)
    (tube : OpenPartialHomeomorph (Sphere E × V) M) (a : M)
    (p : Sphere E) (q : Sphere V) (z₀ : Slice m n)
    (b : (Fin m → ℝ) → I → ℝ) (ν : (Fin m → ℝ) → V →L[ℝ] (I → ℝ))
    (Ψ : ℝ × Slice m n → (I → ℝ) × (I → ℝ))
    (hz : z₀ ∈ (surgerySphereSliceChart p q).target)
    (hB : ContinuousAt b (secondCoordinateProjection z₀))
    (hν : ContinuousAt ν (secondCoordinateProjection z₀))
    (hX : coordinateGeodesicEndpointsStayNear g X (b (secondCoordinateProjection z₀)) 1)
    (hDet : IsUnit (g (b (secondCoordinateProjection z₀))).det)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) (b (secondCoordinateProjection z₀)))
    (hΨ : ContinuousAt Ψ ((0 : ℝ), z₀))
    (hFlow : ∀ᶠ w in 𝓝 ((0 : ℝ), z₀),
      HasDerivAt (fun t => Ψ (t, w.2)) (coordinateGeodesicVectorField g (Ψ w)) w.1) :
    let C := surgerySphereSliceChart (m := m) (n := n) p q
    let B := surgeryCylinderSphereChart (k := m) p
    let x₀ := C.symm z₀
    (∀ᶠ z in 𝓝 z₀,
      Ψ (0, z) = (b (secondCoordinateProjection z), ν (secondCoordinateProjection z) ((C.symm z).2 : V))) →
    (∀ᶠ w in 𝓝 (x₀.1, (0 : V)), chartAt (I → ℝ) a (tube w) = X (b (B w.1), ν (B w.1) w.2)) →
    ∀ᶠ w in 𝓝 ((0 : ℝ), z₀), chartAt (I → ℝ) a (tube ((C.symm w.2).1, w.1 • ((C.symm w.2).2 : V))) = (Ψ w).1 := by
  intro C B x₀ hInit hNative
  let Q (z : Slice m n) : (I → ℝ) × (I → ℝ) :=
    (b (secondCoordinateProjection z), ν (secondCoordinateProjection z) ((C.symm z).2 : V))
  let F (w : Slice m n × ℝ) := Ψ (w.2, w.1)
  have hQ : ContinuousAt Q z₀ := by
    have hP := (secondCoordinateProjection (I := Fin n) (J := Fin m)).continuous.continuousAt (x := z₀)
    have hV : ContinuousAt (fun z => ((C.symm z).2 : V)) z₀ :=
      continuous_subtype_val.continuousAt.comp (C.symm.continuousAt hz).snd
    exact (hB.comp hP).prodMk ((hν.comp hP).clm_apply hV)
  have hSwap : ContinuousAt (Prod.swap : Slice m n × ℝ → ℝ × Slice m n) (z₀, 0) :=
    continuous_swap.continuousAt
  have hF : ContinuousAt F (z₀, 0) := hΨ.comp_of_eq hSwap rfl
  have hFlow' : ∀ᶠ w in 𝓝 (z₀, (0 : ℝ)), HasDerivAt (fun t => F (w.1, t)) (coordinateGeodesicVectorField g (F w)) w.2 :=
    hSwap.tendsto.eventually hFlow
  have hExp := coordinateExponential_eventuallyEq_shortTimeVariation g X F Q z₀ hX hF hQ hInit hFlow' hDet hg
  have hSwap' : ContinuousAt (Prod.swap : ℝ × Slice m n → Slice m n × ℝ) (0, z₀) :=
    continuous_swap.continuousAt
  have hExp' := hSwap'.tendsto.eventually hExp
  let Z (w : ℝ × Slice m n) := ((C.symm w.2).1, w.1 • ((C.symm w.2).2 : V))
  have hC : ContinuousAt (fun w : ℝ × Slice m n => C.symm w.2) (0, z₀) :=
    (C.symm.continuousAt hz).comp continuousAt_snd
  have hZ : ContinuousAt Z (0, z₀) :=
    hC.fst.prodMk (continuousAt_fst.smul (continuous_subtype_val.continuousAt.comp hC.snd))
  have hZ₀ : Z (0, z₀) = (x₀.1, 0) := by simp [Z, x₀]
  have hNear := (hZ₀ ▸ hZ.tendsto).eventually hNative
  have hBaseNear : ∀ᶠ w in 𝓝 z₀, secondCoordinateProjection w ∈ B.target :=
    (C.open_target.eventually_mem hz).mono fun z hz' => by
      change z ∈ (surgerySphereSliceChart (m := m) (n := n) p q).target at hz'
      simp [surgerySphereSliceChart, and_comm] at hz'
      exact hz'.1
  have hProj : Tendsto (Prod.snd : ℝ × Slice m n → Slice m n) (𝓝 (0, z₀)) (𝓝 z₀) := continuous_snd.continuousAt
  have hBz : ∀ᶠ w in 𝓝 ((0 : ℝ), z₀), secondCoordinateProjection w.2 ∈ B.target := hProj.eventually hBaseNear
  filter_upwards [hExp', hNear, hBz] with w hwExp hwN hwB
  have hEq : B ((C.symm w.2).1) = secondCoordinateProjection w.2 := by
    change B ((C.symm w.2).1) = _
    rw [surgerySphereSliceChart_symm_apply]
    exact B.right_inv hwB
  change chartAt (I → ℝ) a (tube (Z w)) = (Ψ w).1
  refine hwN.trans ?_
  change X (b (B ((C.symm w.2).1)), ν (B ((C.symm w.2).1)) (w.1 • ((C.symm w.2).2 : V))) = _
  rw [hEq, map_smul]
  exact hwExp

end

end Uniruledness.AbelianCover
