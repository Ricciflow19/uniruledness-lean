import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Uniruledness.AbelianCover.FermatAnalyticLocalChart

/-!
# Local flat coordinates for the nowhere-zero Fermat differential
-/

namespace Uniruledness.AbelianCover

open Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 5000000 in
/-- Near a complex point of the affine Fermat cubic with second
coordinate nonzero, the primitive of (y\,dx-x\,dy) is an invertible
holomorphic coordinate. Its local differential is the Fermat form. -/
theorem fermat_localDifferential_has_flatCoordinate {a b : ℂ}
    (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    ∃ (ψ Φ inv : ℂ → ℂ), ψ a = b ∧ Φ a = 0 ∧
      (∀ᶠ z in 𝓝 a, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
        HasDerivAt Φ (ψ z - z * deriv ψ z) z) ∧
      (∀ᶠ z in 𝓝 a, inv (Φ z) = z) ∧ (∀ᶠ z in 𝓝 (Φ a), Φ (inv z) = z) ∧
      HasStrictDerivAt Φ ((-1 : ℂ) / b ^ 2) a ∧
      HasStrictDerivAt inv (((-1 : ℂ) / b ^ 2)⁻¹) (Φ a) := by
  obtain ⟨ψ, Φ, r, hψ, hr, hΦ, hGraph, hDeriv, hNonzero⟩ :=
    fermat_localDifferential_has_primitive he hb
  have hBall : ∀ᶠ z in 𝓝 a, z ∈ ball a r := ball_mem_nhds a hr
  have hψ₀ : AnalyticAt ℂ ψ a := (hGraph a (mem_ball_self hr)).1
  have hC : ContinuousAt (fun z => ψ z - z * deriv ψ z) a := by
    exact hψ₀.continuousAt.sub (continuousAt_id.mul hψ₀.deriv.continuousAt)
  have hE : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
      HasDerivAt Φ (ψ z - z * deriv ψ z) z := hBall.mono hGraph
  have hStrict := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (hE.mono fun _ hz => hz.2.2) hC
  have hValue := hStrict.hasDerivAt.unique hDeriv
  rw [hValue] at hStrict
  have hn : (-1 : ℂ) / b ^ 2 ≠ 0 := hDeriv.deriv ▸ hNonzero
  let inv := hStrict.localInverse Φ ((-1 : ℂ) / b ^ 2) a hn
  exact ⟨ψ, Φ, inv, hψ, hΦ, hE, hStrict.eventually_left_inverse hn,
    hStrict.eventually_right_inverse hn, hStrict, hStrict.to_localInverse hn⟩

end

end Uniruledness.AbelianCover
