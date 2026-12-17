import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

/-!
# Analytic local graphs and primitives on the Fermat cubic
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set
open scoped Topology

noncomputable section

private def fermatRatio (b z : ℂ) : ℂ := (-1 - z ^ 3) / b ^ 3

private def fermatBranch (b z : ℂ) : ℂ :=
  b * Complex.exp (Complex.log (fermatRatio b z) / 3)

private theorem fermatRatio_continuous (b : ℂ) : Continuous (fermatRatio b) := by
  unfold fermatRatio
  fun_prop

private theorem fermatRatio_base {a b : ℂ} (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    fermatRatio b a = 1 := by
  rw [fermatRatio, show -1 - a ^ 3 = b ^ 3 by linear_combination -he, div_self (pow_ne_zero 3 hb)]

private theorem fermatBranch_base {a b : ℂ} (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    fermatBranch b a = b := by
  simp only [fermatBranch, fermatRatio_base he hb, Complex.log_one, zero_div, Complex.exp_zero, mul_one]

private theorem fermatBranch_ne_zero {b : ℂ} (hb : b ≠ 0) (z : ℂ) : fermatBranch b z ≠ 0 :=
  mul_ne_zero hb (Complex.exp_ne_zero _)

private theorem fermatBranch_equation {b z : ℂ} (hb : b ≠ 0) (hz : fermatRatio b z ∈ slitPlane) :
    z ^ 3 + fermatBranch b z ^ 3 = -1 := by
  unfold fermatBranch
  rw [mul_pow, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 : ℂ) * (Complex.log (fermatRatio b z) / 3) = Complex.log (fermatRatio b z) by ring,
    Complex.exp_log (slitPlane_ne_zero hz), fermatRatio]
  field_simp [hb] <;> ring

private theorem fermatBranch_analytic {b z : ℂ} (hz : fermatRatio b z ∈ slitPlane) :
    AnalyticAt ℂ (fermatBranch b) z := by
  have h : AnalyticAt ℂ (fermatRatio b) z := by
    unfold fermatRatio
    fun_prop
  unfold fermatBranch
  have hLog : AnalyticAt ℂ (fun x => Complex.log (fermatRatio b x) / (3 : ℂ)) z :=
    (h.clog hz).div_const
  exact analyticAt_const.mul hLog.cexp'

private theorem fermatBranch_near_eq {a b : ℂ} (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (a, b), v.1 ^ 3 + v.2 ^ 3 = -1 ↔ v.2 = fermatBranch b v.1 := by
  have ha : fermatRatio b a ∈ slitPlane := by rw [fermatRatio_base he hb]; exact one_mem_slitPlane
  have hNear : ∀ᶠ v : ℂ × ℂ in 𝓝 (a, b), fermatRatio b v.1 ∈ slitPlane :=
    (((fermatRatio_continuous b).comp continuous_fst).continuousAt).eventually
      (isOpen_slitPlane.eventually_mem ha)
  let c (v : ℂ × ℂ) := v.2 ^ 2 + v.2 * fermatBranch b v.1 + fermatBranch b v.1 ^ 2
  have hB : ContinuousAt (fermatBranch b) a := (fermatBranch_analytic ha).continuousAt
  have hFst : ContinuousAt (Prod.fst : ℂ × ℂ → ℂ) (a, b) := continuous_fst.continuousAt
  have hBranch : ContinuousAt (fun v : ℂ × ℂ => fermatBranch b v.1) (a, b) := hB.comp' hFst
  have hc : ContinuousAt c (a, b) :=
    ((continuous_snd.continuousAt.pow 2).add (continuous_snd.continuousAt.mul hBranch)).add (hBranch.pow 2)
  have hn : c (a, b) ≠ 0 := by
    change b ^ 2 + b * fermatBranch b a + fermatBranch b a ^ 2 ≠ 0
    rw [fermatBranch_base he hb, show b ^ 2 + b * b + b ^ 2 = 3 * b ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hNZ : ∀ᶠ v in 𝓝 (a, b), c v ≠ 0 :=
    hc.eventually (isOpen_compl_singleton.eventually_mem hn)
  filter_upwards [hNear, hNZ] with v hv hnz
  have hψ := fermatBranch_equation hb hv
  constructor
  · intro h
    have hProd : (v.2 - fermatBranch b v.1) * c v = 0 := by
      dsimp only [c]
      linear_combination h - hψ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hnz)
  · intro h
    rw [h]
    exact hψ

set_option maxHeartbeats 3500000 in
private theorem fermatBranch_differential {b z : ℂ} (hb : b ≠ 0) (hz : fermatRatio b z ∈ slitPlane) :
    fermatBranch b z - z * deriv (fermatBranch b) z = (-1 : ℂ) / fermatBranch b z ^ 2 := by
  have hNear : ∀ᶠ w in 𝓝 z, fermatRatio b w ∈ slitPlane :=
    (fermatRatio_continuous b).continuousAt.eventually (isOpen_slitPlane.eventually_mem hz)
  have hGraph : (fun w => w ^ 3 + fermatBranch b w ^ 3) =ᶠ[𝓝 z] fun _ => (-1 : ℂ) := by
    filter_upwards [hNear] with w hw
    exact fermatBranch_equation hb hw
  have hDeriv := ((hasDerivAt_id z).pow 3).add
    (((fermatBranch_analytic hz).differentiableAt.hasDerivAt).pow 3)
  have hZero := (hasDerivAt_const z (-1 : ℂ)).congr_of_eventuallyEq hGraph
  have hRel : z ^ 2 + fermatBranch b z ^ 2 * deriv (fermatBranch b) z = 0 := by
    have h := hDeriv.unique hZero
    norm_num at h
    linear_combination h / 3
  apply (eq_div_iff (pow_ne_zero 2 (fermatBranch_ne_zero hb z))).mpr
  linear_combination fermatBranch_equation hb hz - z * hRel

/-- At a point with nonzero second coordinate, a complex affine Fermat
chart is locally a holomorphic graph over its first coordinate. -/
theorem fermat_localAnalyticGraph {a b : ℂ} (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ a = b ∧ (∀ᶠ z in 𝓝 a, AnalyticAt ℂ ψ z) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (a, b), v.1 ^ 3 + v.2 ^ 3 = -1 ↔ v.2 = ψ v.1 := by
  have ha : fermatRatio b a ∈ slitPlane := by rw [fermatRatio_base he hb]; exact one_mem_slitPlane
  have hNear : ∀ᶠ z in 𝓝 a, fermatRatio b z ∈ slitPlane :=
    (fermatRatio_continuous b).continuousAt.eventually (isOpen_slitPlane.eventually_mem ha)
  exact ⟨fermatBranch b, fermatBranch_base he hb, hNear.mono fun _ => fermatBranch_analytic,
    fermatBranch_near_eq he hb⟩

/-- The analytic differential (y\,dx-x\,dy) has a holomorphic
primitive with nonzero derivative around every point of the graph.
Its coefficient there is (-1/y^2). -/
theorem fermat_localDifferential_has_primitive_and_graph {a b : ℂ}
    (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    ∃ (ψ Φ : ℂ → ℂ) (r : ℝ), ψ a = b ∧ 0 < r ∧ Φ a = 0 ∧
      (∀ z ∈ ball a r, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
        HasDerivAt Φ (ψ z - z * deriv ψ z) z) ∧
      HasDerivAt Φ ((-1 : ℂ) / b ^ 2) a ∧ deriv Φ a ≠ 0 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (a, b), v.1 ^ 3 + v.2 ^ 3 = -1 ↔ v.2 = ψ v.1) := by
  let U := fermatRatio b ⁻¹' slitPlane
  have hU : IsOpen U := isOpen_slitPlane.preimage (fermatRatio_continuous b)
  have ha : a ∈ U := by
    change fermatRatio b a ∈ slitPlane
    rw [fermatRatio_base he hb]
    exact one_mem_slitPlane
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU a ha
  let ψ := fermatBranch b
  let ω (z : ℂ) := (-1 : ℂ) / ψ z ^ 2
  have hHol : DifferentiableOn ℂ ω (ball a r) := by
    intro z hz
    have hψ : DifferentiableAt ℂ ψ z := (fermatBranch_analytic (hBall hz)).differentiableAt
    have hConst : DifferentiableAt ℂ (fun _ : ℂ => (-1 : ℂ)) z := differentiableAt_const (-1 : ℂ)
    exact (hConst.div (hψ.pow 2) (pow_ne_zero 2 (fermatBranch_ne_zero hb z))).differentiableWithinAt
  obtain ⟨Φ, hΦ₀, hΦ⟩ := hHol.isExactOn_ball.with_val_at a 0
  have hb' : ψ a = b := fermatBranch_base he hb
  have hd : HasDerivAt Φ ((-1 : ℂ) / b ^ 2) a := by
    have h := hΦ a (mem_ball_self hr)
    simpa only [ω, hb'] using h
  refine ⟨ψ, Φ, r, hb', hr, hΦ₀, ?_, hd, ?_, fermatBranch_near_eq he hb⟩
  · intro z hz
    have h := hBall hz
    have hd' := hΦ z hz
    change HasDerivAt Φ ((-1 : ℂ) / fermatBranch b z ^ 2) z at hd'
    rw [← fermatBranch_differential hb h] at hd'
    exact ⟨fermatBranch_analytic h, fermatBranch_equation hb h, hd'⟩
  · rw [hd.deriv]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hb)

/-- The Fermat one-form has a holomorphic primitive with nonzero
derivative in a neighborhood of the chosen point. -/
theorem fermat_localDifferential_has_primitive {a b : ℂ} (he : a ^ 3 + b ^ 3 = -1) (hb : b ≠ 0) :
    ∃ (ψ Φ : ℂ → ℂ) (r : ℝ), ψ a = b ∧ 0 < r ∧ Φ a = 0 ∧
      (∀ z ∈ ball a r, AnalyticAt ℂ ψ z ∧ z ^ 3 + ψ z ^ 3 = -1 ∧
        HasDerivAt Φ (ψ z - z * deriv ψ z) z) ∧
      HasDerivAt Φ ((-1 : ℂ) / b ^ 2) a ∧ deriv Φ a ≠ 0 := by
  obtain ⟨ψ, Φ, r, hψ, hr, hΦ, hBall, hDiff, hNZ, _⟩ :=
    fermat_localDifferential_has_primitive_and_graph he hb
  exact ⟨ψ, Φ, r, hψ, hr, hΦ, hBall, hDiff, hNZ⟩

end

end Uniruledness.AbelianCover
