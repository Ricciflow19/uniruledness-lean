import Uniruledness.AbelianCover.BeltCrossingLoopAtRegularLevel
import Uniruledness.AbelianCover.FramedBeltOnOrientedRegularLevel

/-! Retain the Morse belt chart and carry its framed crossing circle
to the oriented regular level of the handle decomposition. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance framedMorseBeltCircleDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M]

private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Sphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- The axis and belt sphere of a critical chart transported
to a common regular level. -/
def IsTransportedMorseBeltGeometry (f : M → ℝ) (p : M) (a : ℝ)
    (axis : ℝ → {x : M // f x = a}) (belt : Set {x : M // f x = a}) : Prop :=
  let Q := morseTaylorMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0
  ∃ hQ : Q.IsSymm,
    let neg := morseNegativeEigenvalue Q hQ
    let E := EuclideanSpace ℝ {i : ι // neg i}
    let V := EuclideanSpace ℝ {i : ι // ¬ neg i}
    ∃ (s : ℝ) (hs : 0 < s) (e : OpenPartialHomeomorph M (E × V))
      (H : OpenPartialHomeomorph (E × Sphere V) {x : M // f x = f p + s})
      (D : M ≃ₘ^∞⟮J (ι → ℝ), J (ι → ℝ)⟯ M) (hD : ∀ x, f x = f p + s ↔ f (D x) = a)
      (v : Sphere E) (w : Sphere V) (rMax : ℝ),
      f p + s < a ∧ 0 < rMax ∧ p ∈ e.source ∧ e p = 0 ∧ H.source = ball (0 : E) rMax ×ˢ univ ∧
      (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel s hs z).val) ∧
      axis = (fun u : ℝ => ambientDiffeomorphLevelHomeomorph f D hD (H (u • v.val, w))) ∧
      belt = range (fun q : Sphere V => ambientDiffeomorphLevelHomeomorph f D hD (H (0, q)))

/-- An oriented regular level equipped with a framed circle that
crosses the transported Morse belt exactly once. -/
def HasFramedMorseBeltAtRegularLevel (f : M → ℝ) (p : M) (a : ℝ) (r : ℕ) : Prop :=
  ∃ (axis : ℝ → {x : M // f x = a}) (belt : Set {x : M // f x = a}),
    IsTransportedMorseBeltGeometry (ι := ι) f p a axis belt ∧
    ∃ B : RegularLevelAtlas (I := ι) f a (r + 1),
      letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
      PositiveJacobianAtlas (J (Euc (r + 1))) {x : M // f x = a} ∧
      ∃ T : FramedInteriorCircleTube (J (Euc (r + 1))) {x : M // f x = a} r,
        (∃ z : Circle, ∀ q : Circle, T.tube (q, 0) ∈ belt ↔ q = z) ∧
        ∃ (t₀ : ℝ) (θ : ℝ → ℝ), θ t₀ = 0 ∧ ContDiff ℝ ∞ θ ∧ 0 < deriv θ t₀ ∧
          (fun t => T.tube (Circle.exp (2 * Real.pi * t), 0)) =ᶠ[𝓝 t₀] axis ∘ θ

set_option maxHeartbeats 7500000 in
/-- The transported Morse belt has a smooth framed crossing circle
on the same regular level, with its prescribed axis germ. -/
theorem exists_framed_morse_belt_at_oriented_regular_level
    [SigmaCompactSpace M] (hOrient : PositiveJacobianAtlas (J (ι → ℝ)) M)
    (f : M → ℝ) {p : M} {a : ℝ} {r : ℕ} (hr : 1 < r) (hDim : Fintype.card ι = (r + 1) + 1)
    (hf : ContMDiff (J (ι → ℝ)) (J ℝ) ∞ f)
    (hReg : ∀ x, f x = a → mfderiv (J (ι → ℝ)) (J ℝ) f x ≠ 0)
    (hComp : IsCompact {x | f x = a}) (hBelt : HasBeltCrossingLoopAtRegularLevel (ι := ι) f p a) :
    HasFramedMorseBeltAtRegularLevel (ι := ι) f p a r := by
  obtain ⟨hQ, s, hs, e, H, D, hD, v, w, r₀, rMax, hUp, hr₀, hrMax, hp, hZero, hSrc, hChart,
    γ, _, _, hSmooth⟩ := hBelt
  obtain ⟨_, d, hd, A, hCircle⟩ := hSmooth (by omega)
  have heq : d = r + 1 := by omega
  subst d
  let F := ambientDiffeomorphLevelHomeomorph f D hD
  let axis := fun u : ℝ => F (H (u • v.val, w))
  let belt := range (fun q => F (H (0, q)))
  refine ⟨axis, belt, ?_, ?_⟩
  · exact ⟨hQ, s, hs, e, H, D, hD, v, w, rMax, hUp, hr₀.trans hrMax, hp, hZero, hSrc, hChart, rfl, rfl⟩
  · exact exists_framed_belt_on_oriented_regular_level hOrient f hr hDim hf hReg hComp A hCircle

end

end Uniruledness.AbelianCover
