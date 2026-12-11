import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

/-!
# Analytic local branches of the nonzero cubic roots
-/

namespace Uniruledness.AbelianCover

open Complex Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def normalizedCubicValue (g : E → ℂ) (u : ℂ) (x : E) : ℂ := g x / u ^ 3

private def analyticCubicBranch (g : E → ℂ) (u : ℂ) (x : E) : ℂ :=
  u * Complex.exp (Complex.log (normalizedCubicValue g u x) / 3)

private theorem analyticCubicBranch_cubic {g : E → ℂ} {u : ℂ} {x : E}
    (hu : u ≠ 0) (hx : normalizedCubicValue g u x ∈ slitPlane) :
    analyticCubicBranch g u x ^ 3 = g x := by
  unfold analyticCubicBranch
  rw [mul_pow, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 : ℂ) * (Complex.log (normalizedCubicValue g u x) / 3) =
       Complex.log (normalizedCubicValue g u x) by ring,
    Complex.exp_log (slitPlane_ne_zero hx), normalizedCubicValue]
  field_simp [hu]

set_option maxHeartbeats 5100000 in
/-- An analytic function admits a uniquely specified local branch of
the cube root through any selected nonzero root at the base point. -/
theorem exists_analyticCubicRoot {g : E → ℂ} {x : E} {u : ℂ}
    (hg : AnalyticAt ℂ g x) (hu : u ≠ 0) (hRoot : u ^ 3 = g x) :
    ∃ ψ : E → ℂ, ψ x = u ∧ AnalyticAt ℂ ψ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ^ 3 = g y) ∧
      ∀ᶠ v : E × ℂ in 𝓝 (x, u), v.2 ^ 3 = g v.1 ↔ v.2 = ψ v.1 := by
  let ψ := analyticCubicBranch g u
  have hBase : normalizedCubicValue g u x = 1 := by
    rw [normalizedCubicValue, ← hRoot, div_self (pow_ne_zero 3 hu)]
  have hψ : ψ x = u := by
    simp only [ψ, analyticCubicBranch, hBase, Complex.log_one, zero_div, Complex.exp_zero, mul_one]
  have hNorm : AnalyticAt ℂ (normalizedCubicValue g u) x := hg.div_const
  have hSlit : normalizedCubicValue g u x ∈ slitPlane := by rw [hBase]; exact one_mem_slitPlane
  have hLog : AnalyticAt ℂ (fun y => Complex.log (normalizedCubicValue g u y) / (3 : ℂ)) x :=
    (hNorm.clog hSlit).div_const
  have hAna : AnalyticAt ℂ ψ x := analyticAt_const.mul hLog.cexp'
  have hNear : ∀ᶠ y in 𝓝 x, normalizedCubicValue g u y ∈ slitPlane :=
    hNorm.continuousAt.eventually (isOpen_slitPlane.eventually_mem hSlit)
  have hPower : ∀ᶠ y in 𝓝 x, ψ y ^ 3 = g y := hNear.mono fun _ hy => analyticCubicBranch_cubic hu hy
  refine ⟨ψ, hψ, hAna, hPower, ?_⟩
  have hFst : ContinuousAt (Prod.fst : E × ℂ → E) (x, u) := continuous_fst.continuousAt
  have hG : ∀ᶠ v : E × ℂ in 𝓝 (x, u), ψ v.1 ^ 3 = g v.1 := hFst.eventually hPower
  have hC : ContinuousAt (fun v : E × ℂ => ψ v.1) (x, u) := hAna.continuousAt.comp' hFst
  let c (v : E × ℂ) : ℂ := v.2 ^ 2 + v.2 * ψ v.1 + ψ v.1 ^ 2
  have hc : ContinuousAt c (x, u) :=
    ((continuous_snd.continuousAt.pow 2).add (continuous_snd.continuousAt.mul hC)).add (hC.pow 2)
  have hNZ : c (x, u) ≠ 0 := by
    change u ^ 2 + u * ψ x + ψ x ^ 2 ≠ 0
    rw [hψ, show u ^ 2 + u * u + u ^ 2 = 3 * u ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  have hN : ∀ᶠ v in 𝓝 (x, u), c v ≠ 0 :=
    hc.eventually (isOpen_compl_singleton.eventually_mem hNZ)
  filter_upwards [hG, hN] with v hv hn
  constructor
  · intro e
    have hp : (v.2 - ψ v.1) * c v = 0 := by
      dsimp only [c]
      linear_combination e - hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)
  · intro e
    rw [e, hv]

end

end Uniruledness.AbelianCover
