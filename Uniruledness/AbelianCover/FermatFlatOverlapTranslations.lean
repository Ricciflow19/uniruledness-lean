import Mathlib.Analysis.Calculus.MeanValue
import Uniruledness.AbelianCover.FermatAnalyticDifferentialTransitions

/-!
# Local translations of the Fermat flat coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Set Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two primitives of the Fermat one-form in cyclic affine coordinates
have the same derivative after applying the change of coordinates. -/
theorem fermatFlatPrimitive_change_first_deriv
    {x y F G ψ : ℂ → ℂ} {a dx dy dψ : ℂ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a)
    (hCurve : ∀ᶠ z in 𝓝 a, x z ^ 3 + y z ^ 3 = -1) (h₀ : x a ≠ 0)
    (hψ : HasDerivAt ψ dψ (y a / x a))
    (hGraph : (fun z => ψ (y z / x z)) =ᶠ[𝓝 a] fun z => (x z)⁻¹)
    (hF : HasDerivAt F (y a * dx - x a * dy) a)
    (hG : HasDerivAt G (ψ (y a / x a) - (y a / x a) * dψ) (y a / x a)) :
    HasDerivAt (fun z => G (y z / x z) - F z) 0 a := by
  let c := y a / x a
  let dc := (dy * x a - y a * dx) / x a ^ 2
  have hC : HasDerivAt (fun z => y z / x z) dc a := hy.div hx h₀
  have hComp : HasDerivAt (fun z => ψ (y z / x z)) (dψ * dc) a := hψ.comp a hC
  have hInv : HasDerivAt (fun z => (x z)⁻¹) (dψ * dc) a :=
    hComp.congr_of_eventuallyEq hGraph.symm
  have hT := fermatAnalyticDifferential_change_first hx hy hCurve h₀
  have hValue : (x a)⁻¹ = ψ c := hGraph.self_of_nhds.symm
  rw [hC.deriv, hInv.deriv, hValue] at hT
  change ψ c * dc - c * (dψ * dc) = _ at hT
  have hG' : HasDerivAt (fun z => G (y z / x z)) ((ψ c - c * dψ) * dc) a := hG.comp a hC
  have hDiff : (ψ c - c * dψ) * dc - (y a * dx - x a * dy) = 0 := by
    linear_combination hT
  show HasDerivAt ((fun z => G (y z / x z)) - F) 0 a
  rw [← hDiff]
  exact hG'.sub hF

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The other cyclic overlap also preserves the derivative of a
primitive of the Fermat one-form. -/
theorem fermatFlatPrimitive_change_second_deriv
    {x y F G ψ : ℂ → ℂ} {a dx dy dψ : ℂ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a)
    (hCurve : ∀ᶠ z in 𝓝 a, x z ^ 3 + y z ^ 3 = -1) (h₀ : y a ≠ 0)
    (hψ : HasDerivAt ψ dψ (y a)⁻¹)
    (hGraph : (fun z => ψ (y z)⁻¹) =ᶠ[𝓝 a] fun z => x z / y z)
    (hF : HasDerivAt F (y a * dx - x a * dy) a)
    (hG : HasDerivAt G (ψ (y a)⁻¹ - (y a)⁻¹ * dψ) (y a)⁻¹) :
    HasDerivAt (fun z => G (y z)⁻¹ - F z) 0 a := by
  let c := (y a)⁻¹
  let dc := -(dy / y a ^ 2)
  have hC : HasDerivAt (fun z => (y z)⁻¹) dc a := hy.inv h₀
  have hComp : HasDerivAt (fun z => ψ (y z)⁻¹) (dψ * dc) a := hψ.comp a hC
  have hDiv : HasDerivAt (fun z => x z / y z) (dψ * dc) a :=
    hComp.congr_of_eventuallyEq hGraph.symm
  have hT := fermatAnalyticDifferential_change_second hx hy hCurve h₀
  have hValue : x a / y a = ψ c := hGraph.self_of_nhds.symm
  rw [hC.deriv, hDiv.deriv, hValue] at hT
  change ψ c * dc - c * (dψ * dc) = _ at hT
  have hG' : HasDerivAt (fun z => G (y z)⁻¹) ((ψ c - c * dψ) * dc) a := hG.comp a hC
  have hDiff : (ψ c - c * dψ) * dc - (y a * dx - x a * dy) = 0 := by
    linear_combination hT
  show HasDerivAt ((fun z => G (y z)⁻¹) - F) 0 a
  rw [← hDiff]
  exact hG'.sub hF

set_option maxHeartbeats 7000000 in
/-- In a neighborhood where the derivatives of two flat coordinates
agree, their transition differs from the identity by a translation. -/
theorem localFlatCoordinates_eq_add_of_eventually_deriv_eq
    {F G : ℂ → ℂ} {a : ℂ}
    (h : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ F z ∧ DifferentiableAt ℂ G z ∧ deriv F z = deriv G z) :
    ∃ b : ℂ, ∀ᶠ z in 𝓝 a, F z = G z + b := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp h
  have hF : DifferentiableOn ℂ F (ball a r) :=
    fun _ hz => (hBall hz).1.differentiableWithinAt
  have hG : DifferentiableOn ℂ G (ball a r) :=
    fun _ hz => (hBall hz).2.1.differentiableWithinAt
  obtain ⟨b, hb⟩ := isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball a r).isPreconnected
    hF hG (fun _ hz => (hBall hz).2.2)
  have hNear : ∀ᶠ z in 𝓝 a, z ∈ ball a r := ball_mem_nhds a hr
  exact ⟨b, hNear.mono hb⟩

end

end Uniruledness.AbelianCover
