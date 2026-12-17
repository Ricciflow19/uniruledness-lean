import Uniruledness.AbelianCover.HolomorphicCotangentExteriorDerivative

/-!
# Exterior derivatives of the real and imaginary parts of corrected potentials
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private theorem extDeriv_oneForm_fun_sub {x : E} {f g : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    extDeriv (fun y => f y - g y) x = extDeriv f x - extDeriv g x := by
  have hEq : (fun y => f y - g y) = f + (-1 : ℝ) • g := by
    funext y
    change f y - g y = f y + (-1 : ℝ) • g y
    rw [sub_eq_add_neg]
    exact congrArg (f y + ·) (neg_one_smul ℝ (g y)).symm
  rw [hEq, extDeriv_add hf (hg.const_smul (-1 : ℝ)), extDeriv_smul, neg_one_smul, sub_eq_add_neg]

private theorem complexCovectorRealOneForm_im_I_smul (b : E → E →L[ℂ] ℂ) :
    complexCovectorRealOneForm imCLM (fun x => I • b x) = complexCovectorRealOneForm reCLM b := by
  funext x
  ext v
  change (I * b x (v 0)).im = (b x (v 0)).re
  exact I_mul_im _

private theorem complexCovectorRealOneForm_re_I_smul (b : E → E →L[ℂ] ℂ) :
    complexCovectorRealOneForm reCLM (fun x => I • b x) =
      (-1 : ℝ) • complexCovectorRealOneForm imCLM b := by
  funext x
  ext v
  change (I * b x (v 0)).re = (-1 : ℝ) * (b x (v 0)).im
  rw [I_mul_re, neg_one_mul]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The imaginary and negative real derivatives of a corrected
complex potential recover the two real curvatures up to derivatives
of the holomorphic correction. -/
theorem extDeriv_correctedComplexPotential_components {n : ℕ}
    {p q : (Fin n → ℂ) → ℝ} {b : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] ℂ} {x : Fin n → ℂ}
    (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) (hb : DifferentiableAt ℂ b x) :
    let B := fun y => potentialComplexCovector p y + I • potentialComplexCovector q y - b y
    (extDeriv (complexCovectorRealOneForm imCLM B) x =
        extDeriv (complexPotentialOneForm p) x - extDeriv (complexCovectorRealOneForm imCLM b) x) ∧
      (extDeriv (complexCovectorRealOneForm reCLM B) x =
        -extDeriv (complexPotentialOneForm q) x - extDeriv (complexCovectorRealOneForm reCLM b) x) := by
  let P := potentialComplexCovector p
  let Q := potentialComplexCovector q
  let B := fun y => P y + I • Q y - b y
  have hLin (L : ℂ →L[ℝ] ℝ) :
      complexCovectorRealOneForm L B =
        fun y => (complexCovectorRealOneForm L P y + complexCovectorRealOneForm L (fun z => I • Q z) y) -
          complexCovectorRealOneForm L b y := by
    funext y
    change (complexCovectorRealOneFormMap L) (P y + I • Q y - b y) = _
    rw [map_sub, map_add]
    rfl
  have hP (L : ℂ →L[ℝ] ℝ) : DifferentiableAt ℝ (complexCovectorRealOneForm L P) x :=
    (complexCovectorRealOneFormMap L).differentiableAt.comp x
      ((potentialComplexCovector_contDiffAt hp).differentiableAt (by simp))
  have hQ (L : ℂ →L[ℝ] ℝ) : DifferentiableAt ℝ (complexCovectorRealOneForm L Q) x :=
    (complexCovectorRealOneFormMap L).differentiableAt.comp x
      ((potentialComplexCovector_contDiffAt hq).differentiableAt (by simp))
  have hB (L : ℂ →L[ℝ] ℝ) : DifferentiableAt ℝ (complexCovectorRealOneForm L b) x :=
    (complexCovectorRealOneFormMap L).differentiableAt.comp x (hb.restrictScalars ℝ)
  have hSumIm : DifferentiableAt ℝ (fun y =>
      complexCovectorRealOneForm imCLM P y + complexCovectorRealOneForm reCLM Q y) x :=
    (hP imCLM).add (hQ reCLM)
  have hScaled : DifferentiableAt ℝ ((-1 : ℝ) • complexCovectorRealOneForm imCLM Q) x :=
    (hQ imCLM).const_smul (-1 : ℝ)
  have hSumRe : DifferentiableAt ℝ (fun y =>
      complexCovectorRealOneForm reCLM P y + ((-1 : ℝ) • complexCovectorRealOneForm imCLM Q) y) x :=
    (hP reCLM).add hScaled
  constructor
  · change extDeriv (complexCovectorRealOneForm imCLM B) x = _
    rw [hLin imCLM, complexCovectorRealOneForm_im_I_smul,
      extDeriv_oneForm_fun_sub hSumIm (hB imCLM),
      extDeriv_fun_add (hP imCLM) (hQ reCLM),
      extDeriv_complexCovectorRealOneForm_re_potential (hq.of_le (by simp)),
      add_zero, complexCovectorRealOneForm_im_potential]
  · change extDeriv (complexCovectorRealOneForm reCLM B) x = _
    rw [hLin reCLM, complexCovectorRealOneForm_re_I_smul,
      extDeriv_oneForm_fun_sub hSumRe (hB reCLM),
      extDeriv_fun_add (hP reCLM) hScaled, extDeriv_smul,
      extDeriv_complexCovectorRealOneForm_re_potential (hp.of_le (by simp)),
      zero_add, neg_one_smul, complexCovectorRealOneForm_im_potential]

end

end Uniruledness.AbelianCover
