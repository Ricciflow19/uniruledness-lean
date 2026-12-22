import Uniruledness.AbelianCover.QuadraticMorseLowerCore
import Uniruledness.AbelianCover.MorseSublevelCutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Lowering the critical value in the quadratic chart by a
controlled radial cutoff preserves the sole critical point. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff InnerProductSpace

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weighted squared radius for the Morse sublevel cutoff. -/
def morseSublevelRadiusSq (z : E × V) : ℝ := ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2

/-- Lower the quadratic value by a cutoff of the weighted radius. -/
def loweredQuadraticMorse (μ : ℝ → ℝ) (z : E × V) : ℝ :=
  quadraticMorseFunction z - μ (morseSublevelRadiusSq z)

theorem contDiff_morseSublevelRadiusSq : ContDiff ℝ ∞ (morseSublevelRadiusSq (E := E) (V := V)) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))

theorem contDiff_loweredQuadraticMorse {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (loweredQuadraticMorse (E := E) (V := V) μ) :=
  ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)).sub
    (hμ.comp contDiff_morseSublevelRadiusSq)

/-- The positive directions can be given greater weight
to use a thinner tube about the descending disk. -/
def weightedMorseRadiusSq (κ : ℝ) (z : E × V) : ℝ := ‖z.1‖ ^ 2 + κ * ‖z.2‖ ^ 2

/-- Lower the chart height with a weighted radial cutoff. -/
def loweredWeightedQuadraticMorse (κ : ℝ) (μ : ℝ → ℝ) (z : E × V) : ℝ :=
  quadraticMorseFunction z - μ (weightedMorseRadiusSq κ z)

theorem contDiff_weightedMorseRadiusSq (κ : ℝ) :
    ContDiff ℝ ∞ (weightedMorseRadiusSq (E := E) (V := V) κ) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))

theorem contDiff_loweredWeightedQuadraticMorse (κ : ℝ) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (loweredWeightedQuadraticMorse (E := E) (V := V) κ μ) :=
  ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)).sub
    (hμ.comp (contDiff_weightedMorseRadiusSq κ))

/-- With an arbitrary weight on the positive block, the
differential still separates the two quadratic eigenspaces. -/
theorem fderiv_loweredWeightedQuadraticMorse_apply (κ : ℝ) {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ)
    (z w : E × V) :
    fderiv ℝ (loweredWeightedQuadraticMorse κ μ) z w =
      2 * (1 - κ * deriv μ (weightedMorseRadiusSq κ z)) * ⟪z.2, w.2⟫_ℝ -
      2 * (1 + deriv μ (weightedMorseRadiusSq κ z)) * ⟪z.1, w.1⟫_ℝ := by
  let A : E × V →L[ℝ] ℝ := (2 • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ E V)
  let B : E × V →L[ℝ] ℝ := (2 • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ E V)
  have hA : HasFDerivAt (fun w : E × V => ‖w.1‖ ^ 2) A z :=
    (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ E V).hasFDerivAt
  have hB : HasFDerivAt (fun w : E × V => ‖w.2‖ ^ 2) B z :=
    (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ E V).hasFDerivAt
  have hS : HasFDerivAt (weightedMorseRadiusSq κ) (A + κ • B) z := hA.add (hB.const_mul κ)
  have hM := (hμ (weightedMorseRadiusSq κ z)).hasDerivAt.hasFDerivAt.comp z hS
  have hF := ((hB.sub hA).sub hM)
  have hEq := congrArg (fun F : E × V →L[ℝ] ℝ => F w) hF.fderiv
  change fderiv ℝ (loweredWeightedQuadraticMorse κ μ) z w = _ at hEq
  rw [hEq]
  simp only [A, B, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- The derivative bound prevents any new critical point when
the cutoff lowers the original critical value. -/
theorem fderiv_loweredWeightedQuadraticMorse_eq_zero_iff {κ : ℝ} (hκ : 0 ≤ κ) {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ)
    (hμ' : ∀ s, -1 < deriv μ s ∧ deriv μ s ≤ 0) (z : E × V) :
    fderiv ℝ (loweredWeightedQuadraticMorse κ μ) z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    obtain ⟨h₀, h₁⟩ := hμ' (weightedMorseRadiusSq κ z)
    have hu : 0 < 2 * (1 + deriv μ (weightedMorseRadiusSq κ z)) := by linarith
    have hTerm := mul_nonpos_of_nonneg_of_nonpos hκ h₁
    have hv : 0 < 2 * (1 - κ * deriv μ (weightedMorseRadiusSq κ z)) := by linarith
    have ha := congrArg (fun L : E × V →L[ℝ] ℝ => L (z.1, 0)) hz
    have hb := congrArg (fun L : E × V →L[ℝ] ℝ => L (0, z.2)) hz
    change fderiv ℝ (loweredWeightedQuadraticMorse κ μ) z (z.1, 0) = 0 at ha
    change fderiv ℝ (loweredWeightedQuadraticMorse κ μ) z (0, z.2) = 0 at hb
    simp only [fderiv_loweredWeightedQuadraticMorse_apply κ hμ,
      inner_zero_right, mul_zero, zero_sub, neg_eq_zero, sub_zero] at ha hb
    exact Prod.ext (inner_self_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hu.ne'))
      (inner_self_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hv.ne'))
  · rintro rfl
    apply ContinuousLinearMap.ext
    intro w
    simp [fderiv_loweredWeightedQuadraticMorse_apply κ hμ]

/-- The differential still separates the two eigenspaces. -/
theorem fderiv_loweredQuadraticMorse_apply {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ)
    (z w : E × V) :
    fderiv ℝ (loweredQuadraticMorse μ) z w =
      2 * (1 - 2 * deriv μ (morseSublevelRadiusSq z)) * ⟪z.2, w.2⟫_ℝ -
      2 * (1 + deriv μ (morseSublevelRadiusSq z)) * ⟪z.1, w.1⟫_ℝ :=
  fderiv_loweredWeightedQuadraticMorse_apply 2 hμ z w

/-- The derivative bound prevents any new critical point when
the cutoff lowers the original critical value. -/
theorem fderiv_loweredQuadraticMorse_eq_zero_iff {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ)
    (hμ' : ∀ s, -1 < deriv μ s ∧ deriv μ s ≤ 0) (z : E × V) :
    fderiv ℝ (loweredQuadraticMorse μ) z = 0 ↔ z = 0 :=
  fderiv_loweredWeightedQuadraticMorse_eq_zero_iff two_pos.le hμ hμ' z

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
/-- At fixed negative coordinate, reducing the positive
radius only lowers the modified height. -/
theorem loweredQuadraticMorse_le_of_positive_norm_le {μ : ℝ → ℝ} (hμ : Antitone μ)
    {z w : E × V} (hNeg : z.1 = w.1) (hPos : ‖z.2‖ ≤ ‖w.2‖) :
    loweredQuadraticMorse μ z ≤ loweredQuadraticMorse μ w := by
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hPos 2
  have hR : morseSublevelRadiusSq z ≤ morseSublevelRadiusSq w := by
    unfold morseSublevelRadiusSq
    rw [hNeg]
    linarith
  have hμ' := hμ hR
  unfold loweredQuadraticMorse quadraticMorseFunction
  rw [hNeg]
  linarith

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
/-- The negative disk of any offset below the original
critical height lies in the modified lower sublevel when
the original critical point has been lowered past that offset. -/
theorem loweredQuadraticMorse_negative_axis_le {μ : ℝ → ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : ∀ s, -1 < deriv μ s)
    {a : ℝ} (ha : a ≤ μ 0) (u : E) :
    loweredQuadraticMorse (V := V) μ (u, 0) ≤ -a := by
  let g (s : ℝ) := s + μ s
  have hg (s : ℝ) : HasDerivAt g (1 + deriv μ s) s :=
    (hasDerivAt_id s).add (hμ s).hasDerivAt
  have hgMono : StrictMono g := strictMono_of_deriv_pos
    (fun s => by rw [(hg s).deriv]; linarith [hμ' s])
  have he := hgMono.monotone (sq_nonneg ‖u‖)
  change 0 + μ 0 ≤ ‖u‖ ^ 2 + μ (‖u‖ ^ 2) at he
  simp [loweredQuadraticMorse, morseSublevelRadiusSq, quadraticMorseFunction]
  linarith

end

end Uniruledness.AbelianCover
