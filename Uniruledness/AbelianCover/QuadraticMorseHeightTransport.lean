import Uniruledness.AbelianCover.SmoothHeightTransport
import Uniruledness.AbelianCover.QuadraticMorseGradientFlow
import Uniruledness.AbelianCover.SeparableHeightCancellationModel

/-! Height transport in the normalized quadratic Morse
model, including explicit access along radial trajectories. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

/-- The shifted quadratic Morse model. -/
def quadraticMorseHeight (a : ℝ) (z : E × V) : ℝ := a + quadraticMorseFunction z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem contDiff_quadraticMorseHeight (a : ℝ) :
    ContDiff ℝ ∞ (quadraticMorseHeight (E := E) (V := V) a) :=
  contDiff_const.add ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem fderiv_quadraticMorseHeight_gradientField (a : ℝ) (z : E × V) :
    fderiv ℝ (quadraticMorseHeight a) z (quadraticMorseGradientField z) =
      2 * morseTransverseRadiusSq z := by
  have hQ : ContDiff ℝ ∞ (quadraticMorseFunction (E := E) (V := V)) :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  have he : fderiv ℝ (quadraticMorseHeight a) z = fderiv ℝ quadraticMorseFunction z :=
    ((hQ.differentiable (by simp) z).hasFDerivAt.const_add a).fderiv
  rw [he, fderiv_quadraticMorseFunction_gradientField]
  rfl

/-- The normalized quadratic flow has smooth transverse
height transport, with slope twice the squared radial norm. -/
theorem exists_quadratic_morse_height_transport (a : ℝ) :
    let h := quadraticMorseHeight (E := E) (V := V) a
    ∃ (L : SmoothHeightTransport (D := E × V) h) (τ : (E × V) × ℝ → ℝ),
      ContMDiffOn ((Model (E × V)).prod R) R ∞ τ L.domain ∧
      (∀ z, L.go z = quadraticMorseGradientFlow (τ z) z.1) ∧
      (L.slope = fun z => 2 * morseTransverseRadiusSq z) ∧
      (∀ z b, (z, b) ∈ L.domain ↔ ∃ t, h (quadraticMorseGradientFlow t z) = b ∧
        0 < morseTransverseRadiusSq (quadraticMorseGradientFlow t z)) ∧
      ∀ z b, (z, b) ∈ L.domain → ∀ t, h (quadraticMorseGradientFlow t z) = b →
        L.go (z, b) = quadraticMorseGradientFlow t z := by
  dsimp only
  let Z := E × V
  let h := quadraticMorseHeight (E := E) (V := V) a
  let W (z : Z) : TangentSpace (Model Z) z := quadraticMorseGradientField z
  let Φ (p : Z × ℝ) := quadraticMorseGradientFlow p.2 p.1
  have hh : ContDiff ℝ ∞ h := contDiff_quadraticMorseHeight a
  have hW : ContMDiff (Model Z) ((Model Z).prod (Model Z)) ∞ (fun z => TotalSpace.mk' Z z (W z)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_quadraticMorseGradientField
  have hΦF : ContDiff ℝ ∞ Φ :=
    ((Real.contDiff_exp.comp contDiff_snd.neg).smul (contDiff_fst.fst)).prodMk
      ((Real.contDiff_exp.comp contDiff_snd).smul (contDiff_fst.snd))
  have hΦ : ContMDiff ((Model Z).prod R) (Model Z) ∞ Φ := by
    have he := hΦF.contMDiff
    rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at he
    exact he
  have hZero (z : Z) : Φ (z, 0) = z := quadraticMorseGradientFlow_zero z
  have hFlow (z : Z) : IsMIntegralCurve (I := Model Z) (fun t => Φ (z, t)) W := by
    intro t
    exact hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_quadraticMorseGradientFlow z t).hasFDerivAt
  have hAdd (z : Z) (s t : ℝ) : Φ (z, s + t) = Φ (Φ (z, s), t) := quadraticMorseGradientFlow_add s t z
  have hSlope (z : Z) : mfderiv (Model Z) R h z (W z) = 2 * morseTransverseRadiusSq z := by
    rw [mfderiv_eq_fderiv]
    have hQuad : Differentiable ℝ (quadraticMorseFunction (E := E) (V := V)) :=
      ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ) : ContDiff ℝ 1 quadraticMorseFunction).differentiable (by simp)
    change fderiv ℝ (fun z : Z => a + quadraticMorseFunction z) z (quadraticMorseGradientField z) = _
    rw [((hQuad z).hasFDerivAt.const_add a).fderiv]
    exact fderiv_quadraticMorseFunction_gradientField z
  have hNonneg (z : Z) : (0 : ℝ) ≤ mfderiv (Model Z) R h z (W z) := by
    rw [hSlope]
    exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨L, τ, hτ, hByTime, hDomain, hLSlope, hEval⟩ :=
    exists_smoothHeightTransport_of_flow h hh.contMDiff W hW Φ hΦ hZero hFlow hAdd hNonneg
  refine ⟨L, τ, hτ, hByTime, hLSlope.trans (funext hSlope), ?_, fun z b hz t ht => hEval (z, b) hz t ht⟩
  intro z b
  rw [hDomain]
  change (∃ t, h (Φ (z, t)) = b ∧ (0 : ℝ) < mfderiv (Model Z) R h (Φ (z, t)) (W (Φ (z, t)))) ↔ _
  simp only [hSlope]
  constructor
  · rintro ⟨t, ht, hPos⟩
    change (0 : ℝ) < 2 * morseTransverseRadiusSq (quadraticMorseGradientFlow t z) at hPos
    exact ⟨t, ht, by linarith⟩
  · rintro ⟨t, ht, hPos⟩
    exact ⟨t, ht, mul_pos two_pos hPos⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- A nonzero point on the negative axis attains any
prescribed height below the quadratic critical value. -/
theorem exists_quadratic_morse_negative_axis_height {a b : ℝ} (hab : b < a)
    {z : E} (hz : z ≠ 0) :
    ∃ t : ℝ, quadraticMorseHeight a (quadraticMorseGradientFlow t (z, (0 : V))) = b ∧
      0 < morseTransverseRadiusSq (quadraticMorseGradientFlow t (z, (0 : V))) := by
  let c := Real.sqrt (a - b) / ‖z‖
  have hc := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hab)) (norm_pos_iff.mpr hz)
  let t := -Real.log c
  have hScale : Real.exp (-t) = c := by rw [show -t = Real.log c from neg_neg _, Real.exp_log hc]
  have hNorm : ‖c • z‖ = Real.sqrt (a - b) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  refine ⟨t, ?_, ?_⟩
  · simp [quadraticMorseHeight, quadraticMorseGradientFlow, quadraticMorseFunction, hScale, hNorm,
      Real.sq_sqrt (sub_nonneg.mpr hab.le)]
  · simp [morseTransverseRadiusSq, quadraticMorseGradientFlow, hScale, hNorm,
      Real.sq_sqrt (sub_nonneg.mpr hab.le), sub_pos.mpr hab]

end

end Uniruledness.AbelianCover
