import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A positive radial coordinate that is logarithmic on one end
and the original collar coordinate on the other. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

/-- A smooth, strictly increasing parametrization of the positive radii
can interpolate between an exponential on the inner end and the
identity on the outer end. -/
theorem exists_surgeryRadiusReparametrization {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : ℝ) (r : ℝ → ℝ), 0 < κ ∧ ContDiff ℝ ∞ r ∧
      (∀ s ≤ ε, r s = κ * Real.exp s) ∧ (∀ s ≥ 2 * ε, r s = s) ∧
      (∀ s, 0 < deriv r s) ∧ StrictMono r ∧ range r = Ioi 0 := by
  let κ := ε / (2 * Real.exp (2 * ε))
  let τ (s : ℝ) := Real.smoothTransition ((s - ε) / ε)
  let v (s : ℝ) := κ * Real.exp s
  let r (s : ℝ) := (1 - τ s) * v s + τ s * s
  have hκ : 0 < κ := div_pos hε (mul_pos zero_lt_two (Real.exp_pos _))
  have hv (s : ℝ) : 0 < v s := mul_pos hκ (Real.exp_pos _)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hτMono : Monotone τ := Real.smoothTransition.monotone.comp fun x y hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right hxy ε) hε.le
  have h0 (s : ℝ) : 0 ≤ τ s := Real.smoothTransition.nonneg _
  have h1 (s : ℝ) : τ s ≤ 1 := Real.smoothTransition.le_one _
  have hvSm : ContDiff ℝ ∞ v := contDiff_const.mul Real.contDiff_exp
  have hr : ContDiff ℝ ∞ r := ((contDiff_const.sub hτ).mul hvSm).add (hτ.mul contDiff_id)
  have hInner (s : ℝ) (hs : s ≤ ε) : r s = v s := by
    have hz : τ s = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hε.le)
    simp [r, hz]
  have hOuter (s : ℝ) (hs : 2 * ε ≤ s) : r s = s := by
    have ho : τ s = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith))
    simp [r, ho]
  have hvD (s : ℝ) : HasDerivAt v (v s) s := (Real.hasDerivAt_exp s).const_mul κ
  have hDeriv (s : ℝ) : deriv r s = (1 - τ s) * v s + τ s + deriv τ s * (s - v s) := by
    have hd := (hτ.differentiable (by simp) s).hasDerivAt
    have hExpr := (((hasDerivAt_const s (1 : ℝ)).sub hd).mul (hvD s)).add (hd.mul (hasDerivAt_id s))
    change HasDerivAt r _ s at hExpr
    rw [hExpr.deriv]
    simp only [Pi.sub_apply, id_eq]
    ring
  have hp (s : ℝ) : 0 < deriv r s := by
    by_cases hs : s < ε
    · have hEq : r =ᶠ[𝓝 s] v :=
        (isOpen_Iio.eventually_mem hs).mono fun t ht => hInner t ht.le
      rw [hEq.deriv_eq, (hvD s).deriv]
      exact hv s
    by_cases hs' : 2 * ε < s
    · have hEq : r =ᶠ[𝓝 s] id :=
        (isOpen_Ioi.eventually_mem hs').mono fun t ht => hOuter t ht.le
      rw [hEq.deriv_eq, deriv_id]
      exact zero_lt_one
    have hvs : v s ≤ s := by
      calc
        v s ≤ κ * Real.exp (2 * ε) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (le_of_not_gt hs')) hκ.le
        _ = ε / 2 := by dsimp [κ]; field_simp
        _ ≤ s := (half_le_self hε.le).trans (le_of_not_gt hs)
    have hBlend : 0 < (1 - τ s) * v s + τ s := by
      by_cases h : τ s = 1
      · simp [h]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne (h1 s) h)) (hv s)) (h0 s)
    rw [hDeriv]
    exact add_pos_of_pos_of_nonneg hBlend (mul_nonneg hτMono.deriv_nonneg (sub_nonneg.mpr hvs))
  have hStrict : StrictMono r := strictMono_of_deriv_pos hp
  refine ⟨κ, r, hκ, hr, hInner, hOuter, hp, hStrict, ?_⟩
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    let t := min s ε
    have ht : 0 < r t := by rw [hInner t (min_le_right _ _)]; exact hv t
    exact ht.trans_le (hStrict.monotone (min_le_left _ _))
  · intro hy
    have hy' : 0 < y := hy
    let l := min ε (Real.log (y / κ) - 1)
    let u := max (2 * ε) y + 1
    have hlu : l ≤ u := by
      have hl := min_le_left ε (Real.log (y / κ) - 1)
      have hu := le_max_left (2 * ε) y
      dsimp [l, u]
      linarith
    have hrl : r l ≤ y := by
      rw [hInner l (min_le_left _ _)]
      calc
        v l ≤ κ * Real.exp (Real.log (y / κ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((min_le_right ε _).trans (sub_le_self _ zero_le_one))) hκ.le
        _ = y := by rw [Real.exp_log (div_pos hy' hκ)]; field_simp
    have hru : y ≤ r u := by
      have hu : 2 * ε ≤ u := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      rw [hOuter u hu]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hlu hr.continuous.continuousOn ⟨hrl, hru⟩
    exact ⟨s, hs⟩

/-- The radial parametrization has a smooth inverse on the positive
half-line. On its small-radius end the inverse is the exact shifted logarithm. -/
theorem exists_surgeryRadiusReparametrization_with_inverse {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : ℝ) (r S : ℝ → ℝ), 0 < κ ∧ ContDiff ℝ ∞ r ∧ StrictMono r ∧ (∀ s, 0 < r s) ∧
      (∀ s ≤ ε, r s = κ * Real.exp s) ∧ (∀ s ≥ 2 * ε, r s = s) ∧
      (∀ t > 0, ContDiffAt ℝ ∞ S t ∧ r (S t) = t) ∧
      (∀ s, S (r s) = s) ∧
      ∀ t > 0, t ≤ κ * Real.exp ε → S t = Real.log (t / κ) := by
  classical
  obtain ⟨κ, r, hκ, hr, hInner, hOuter, hDeriv, hStrict, hRange⟩ := exists_surgeryRadiusReparametrization hε
  have hrPos (s : ℝ) : 0 < r s := by
    have h : r s ∈ range r := mem_range_self s
    rwa [hRange] at h
  let S (t : ℝ) := if ht : 0 < t then Classical.choose (show t ∈ range r from hRange.symm ▸ ht) else 0
  have hRS (t : ℝ) (ht : 0 < t) : r (S t) = t := by
    rw [show S t = _ from dite_eq_left ht]
    exact Classical.choose_spec (show t ∈ range r from hRange.symm ▸ ht)
  have hSR (s : ℝ) : S (r s) = s := hStrict.injective (hRS _ (hrPos s))
  refine ⟨κ, r, S, hκ, hr, hStrict, hrPos, hInner, hOuter, ?_, hSR, ?_⟩
  · intro t ht
    let x := S t
    let c := deriv r x
    have hc : c ≠ 0 := (hDeriv x).ne'
    let L : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ c hc
        continuous_toFun := continuous_id.const_smul c
        continuous_invFun := continuous_id.const_smul c⁻¹ }
    have hd : HasFDerivAt r (L : ℝ →L[ℝ] ℝ) x := by
      convert ((hr.differentiable (by simp) x).hasDerivAt.hasFDerivAt) using 1
      apply ContinuousLinearMap.ext
      intro z
      change c * z = z * c
      exact mul_comm c z
    have hs := (hr.contDiffAt (x := x)).to_localInverse hd (by simp : ∞ ≠ 0)
    let U := (hr.contDiffAt (x := x)).toOpenPartialHomeomorph r hd (by simp : ∞ ≠ 0)
    have hAt : r x = t := hRS t ht
    have htU : t ∈ U.target := hAt ▸ U.map_source ((hr.contDiffAt (x := x)).mem_toOpenPartialHomeomorph_source hd
      (by simp : ∞ ≠ 0))
    have hs' : ContDiffAt ℝ ∞ U.symm t := hAt ▸ hs
    have hEq : S =ᶠ[𝓝 t] U.symm := by
      filter_upwards [U.open_target.eventually_mem htU,
        isOpen_Ioi.eventually_mem (show t ∈ Ioi (0 : ℝ) from ht)] with y hy hpos
      exact hStrict.injective ((hRS y hpos).trans (U.right_inv hy).symm)
    exact ⟨hs'.congr_of_eventuallyEq hEq, hRS t ht⟩
  · intro t ht htε
    have hLog : Real.log (t / κ) ≤ ε := (Real.log_le_iff_le_exp (div_pos ht hκ)).mpr
      ((div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using htε))
    apply hStrict.injective
    rw [hRS t ht, hInner _ hLog, Real.exp_log (div_pos ht hκ)]
    field_simp

end

end Uniruledness.AbelianCover
