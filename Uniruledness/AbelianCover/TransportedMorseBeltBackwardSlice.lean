import Uniruledness.AbelianCover.MorseFlowOrbitMeetsLocalSphere
import Uniruledness.AbelianCover.GradientOrbitLimitTransport
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Uniruledness.AbelianCover.QuadraticMorseSurgery

/-! A positive Morse sphere transported along the chosen
flow is exactly its backward limiting set on the marked level. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {F M D E : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold (J F) ∞ M] [T2Space M]

set_option maxHeartbeats 7800000 in
/-- The marked points reached by transporting a small positive Morse sphere
are exactly the points that converge to its center in backward time. -/
theorem mem_range_iff_backward_limit_of_transported_positive_sphere
    (f : M → ℝ) (hf : ContMDiff (J F) R ∞ f)
    (A : CompactGradientLikeFlow (D := F) f) (c : OpenPartialHomeomorph M (D × E))
    {p : M} {a : ℝ} (hpa : f p < a) (h₀ : c p = 0)
    (hPos : ∀ x, f x = a → (0 : ℝ) < mfderiv (J F) R f x (A.field x))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : D × E, ∀ {b d : ℝ}, (0 : ℝ) ∈ Ioo b d →
      (∀ t ∈ Ioo b d, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo b d, A.flow (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    {r R₀ : ℝ} (hr : 0 < r) (hrR : r < R₀)
    (hBall : ∀ z ∈ ball (0 : D × E) R₀, z ∈ c.target ∧ c.symm z ∈ U)
    (e : sphere (0 : E) r → {x // f x = a})
    (hOrbit : ∀ v, ∃ t, (e v).val = A.flow (c.symm (0, v.val), t))
    (hSeed : ∀ v : sphere (0 : E) r,
      Tendsto (fun t => A.flow (c.symm (0, v.val), t)) atBot (𝓝 p)) :
    ∀ z : {x // f x = a},
      z ∈ range e ↔ Tendsto (fun t => A.flow (z.val, t)) atBot (𝓝 p) := by
  intro z
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨t, ht⟩ := hOrbit v
    rw [ht]
    exact tendsto_atBot_orbit_of_time_shift A.flow A.flow_add (hSeed v) t
  · intro hLim
    have hne : z.val ≠ p := fun h => hpa.ne ((congrArg f h).symm.trans z.property)
    obtain ⟨t, v, hv⟩ := exists_morseGradientFlow_meets_positive_sphere
      c A.flow A.flow_zero A.flow_add hU hUS hModel hpU h₀ hLim hne hr hrR hBall
    obtain ⟨s, hs⟩ := hOrbit v
    have hMove : (e v).val = A.flow (z.val, t + s) := by rw [hs, A.flow_add, hv]
    have hEnd : f (A.flow (z.val, t + s)) = a := (congrArg f hMove).symm.trans (e v).property
    have hStart : f (A.flow (z.val, 0)) = a := (congrArg f (A.flow_zero z.val)).trans z.property
    have hTime := eq_orbit_times_of_same_regular_height f hf A.field A.flow A.integral_curve
      A.nonnegative_height hPos z.val hEnd hStart
    exact ⟨v, Subtype.ext (hMove.trans ((congrArg (fun t => A.flow (z.val, t)) hTime).trans
      (A.flow_zero z.val)))⟩

omit [FiniteDimensional ℝ F] [T2Space M] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [InnerProductSpace ℝ E] in
/-- At a framed attaching circle that meets the exact transported belt once,
precisely one point has the old critical center as its backward limit. -/
theorem existsUnique_attachingCircle_backward_limit_of_exact_belt
    {f : M → ℝ} (A : CompactGradientLikeFlow (D := F) f)
    {a : ℝ} {p : M} {r : ℝ}
    (e : sphere (0 : E) r → {x // f x = a})
    (hBelt : ∀ z : {x // f x = a},
      z ∈ range e ↔ Tendsto (fun t => A.flow (z.val, t)) atBot (𝓝 p))
    (attach : Circle → {x // f x = a})
    (hMeet : ∃! z : Circle, attach z ∈ range e) :
    ∃! z : Circle, Tendsto (fun t => A.flow ((attach z).val, t)) atBot (𝓝 p) := by
  obtain ⟨z, hz, hUnique⟩ := hMeet
  exact ⟨z, (hBelt _).mp hz, fun w hw => hUnique w ((hBelt _).mpr hw)⟩

end

end Uniruledness.AbelianCover
