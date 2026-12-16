import Uniruledness.AbelianCover.LoweredQuadraticMorseModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Explicit trajectories in the quadratic Morse chart and
identification of its two stable directions. -/

namespace Uniruledness.AbelianCover

open Filter Function
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The upward gradient-like field in the two Morse eigenspaces. -/
def quadraticMorseGradientField (z : E × V) : E × V := (-z.1, z.2)

theorem contDiff_quadraticMorseGradientField :
    ContDiff ℝ ∞ (quadraticMorseGradientField (E := E) (V := V)) :=
  contDiff_fst.neg.prodMk contDiff_snd

/-- The height increases at a strictly positive rate off the
critical point for this normalized gradient field. -/
theorem fderiv_quadraticMorseFunction_gradientField (z : E × V) :
    fderiv ℝ quadraticMorseFunction z (quadraticMorseGradientField z) =
      2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  have he := fderiv_loweredQuadraticMorse_apply (μ := fun _ => 0) (differentiable_const 0)
    z (quadraticMorseGradientField z)
  have hZero : loweredQuadraticMorse (E := E) (V := V) (fun _ => 0) = quadraticMorseFunction :=
    funext fun x => sub_zero _
  rw [hZero] at he
  simp only [quadraticMorseGradientField, sub_zero, deriv_const,
    mul_zero, add_zero, mul_one, inner_neg_right, real_inner_self_eq_norm_sq] at he
  change fderiv ℝ quadraticMorseFunction z (-z.1, z.2) = _
  rw [he]
  ring

/-- The upward model field remains strictly increasing
away from the center after the weighted lowering. -/
theorem fderiv_loweredWeightedQuadraticMorse_gradientField_pos
    {κ : ℝ} (hκ : 0 ≤ κ) {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ)
    (hμ' : ∀ s, -1 < deriv μ s ∧ deriv μ s ≤ 0) {z : E × V} (hz : z ≠ 0) :
    0 < fderiv ℝ (loweredWeightedQuadraticMorse κ μ) z (quadraticMorseGradientField z) := by
  have hStep := hμ' (weightedMorseRadiusSq κ z)
  have hPositive : 0 < 2 * (1 - κ * deriv μ (weightedMorseRadiusSq κ z)) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hκ hStep.2]
  have hNegative : 0 < 2 * (1 + deriv μ (weightedMorseRadiusSq κ z)) := by
    linarith [hStep.1]
  rw [fderiv_loweredWeightedQuadraticMorse_apply κ hμ]
  simp only [quadraticMorseGradientField, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg, sub_neg_eq_add]
  by_cases hE : z.1 = 0
  · have hV : z.2 ≠ 0 := fun h => hz (Prod.ext hE h)
    exact add_pos_of_pos_of_nonneg (mul_pos hPositive (sq_pos_of_pos (norm_pos_iff.mpr hV)))
      (mul_nonneg hNegative.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hPositive.le (sq_nonneg _))
      (mul_pos hNegative (sq_pos_of_pos (norm_pos_iff.mpr hE)))

/-- Time advances by shrinking the negative coordinate and
expanding the positive coordinate exponentially. -/
def quadraticMorseGradientFlow (t : ℝ) (z : E × V) : E × V :=
  (Real.exp (-t) • z.1, Real.exp t • z.2)

@[simp]
theorem quadraticMorseGradientFlow_zero (z : E × V) : quadraticMorseGradientFlow 0 z = z := by
  simp [quadraticMorseGradientFlow]

theorem quadraticMorseGradientFlow_add (s t : ℝ) (z : E × V) :
    quadraticMorseGradientFlow (s + t) z = quadraticMorseGradientFlow t (quadraticMorseGradientFlow s z) := by
  apply Prod.ext
  · simp only [quadraticMorseGradientFlow, neg_add, Real.exp_add, smul_smul]
    rw [mul_comm]
  · simp only [quadraticMorseGradientFlow, Real.exp_add, smul_smul]
    rw [mul_comm]

theorem hasDerivAt_quadraticMorseGradientFlow (z : E × V) (t : ℝ) :
    HasDerivAt (fun s => quadraticMorseGradientFlow s z)
      (quadraticMorseGradientField (quadraticMorseGradientFlow t z)) t := by
  have hN := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hP := Real.hasDerivAt_exp t
  have hPair := (hN.smul_const z.1).hasFDerivAt.prodMk (hP.smul_const z.2).hasFDerivAt
  simpa only [quadraticMorseGradientFlow, quadraticMorseGradientField, mul_neg, mul_one, neg_smul, comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hPair.hasDerivAt

/-- A nonconstant trajectory traverses every attained regular
height only once in the quadratic model. -/
theorem strictMono_height_quadraticMorseGradientFlow {z : E × V} (hz : z ≠ 0) :
    StrictMono (fun t => quadraticMorseFunction (quadraticMorseGradientFlow t z)) := by
  apply strictMono_of_deriv_pos
  intro t
  let w := quadraticMorseGradientFlow t z
  have hQ : Differentiable ℝ (quadraticMorseFunction (E := E) (V := V)) :=
    ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ) : ContDiff ℝ 1 quadraticMorseFunction).differentiable (by simp)
  change 0 < deriv (quadraticMorseFunction ∘ fun s => quadraticMorseGradientFlow s z) t
  rw [((hQ w).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_quadraticMorseGradientFlow z t)).deriv,
    fderiv_quadraticMorseFunction_gradientField]
  have hw : w ≠ 0 := by
    intro he
    have hu := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    change Real.exp (-t) • z.1 = 0 at hu
    change Real.exp t • z.2 = 0 at hv
    exact hz (Prod.ext (smul_eq_zero.mp hu |>.resolve_left (Real.exp_ne_zero _))
      (smul_eq_zero.mp hv |>.resolve_left (Real.exp_ne_zero _)))
  change 0 < 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  by_contra! hn
  have hu : ‖w.1‖ = 0 := by nlinarith [sq_nonneg ‖w.2‖]
  have hv : ‖w.2‖ = 0 := by nlinarith [sq_nonneg ‖w.1‖]
  exact hw (Prod.ext (norm_eq_zero.mp hu) (norm_eq_zero.mp hv))

/-- The stable trajectories of the upward flow are exactly
the negative coordinate axis. -/
theorem tendsto_quadraticMorseGradientFlow_atTop_iff (z : E × V) :
    Tendsto (fun t => quadraticMorseGradientFlow t z) atTop (𝓝 0) ↔ z.2 = 0 := by
  constructor
  · intro h
    by_contra hz
    have h₀ := (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp h
    have h₁ : Tendsto (fun t : ℝ => ‖(quadraticMorseGradientFlow t z).2‖) atTop atTop := by
      simpa only [quadraticMorseGradientFlow, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.mpr hz)
    exact not_tendsto_atTop_of_tendsto_nhds h₀ h₁
  · intro hz
    have hExp := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h₀ : Tendsto (fun t : ℝ => Real.exp (-t) • z.1) atTop (𝓝 (0 : E)) := by
      simpa using hExp.smul_const z.1
    have h₁ : Tendsto (fun _ : ℝ => (0 : V)) atTop (𝓝 0) := tendsto_const_nhds
    change Tendsto (fun t => quadraticMorseGradientFlow t z) atTop (𝓝 ((0 : E), (0 : V)))
    simpa [quadraticMorseGradientFlow, hz] using h₀.prodMk_nhds h₁

end

end Uniruledness.AbelianCover
