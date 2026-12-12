import Uniruledness.AbelianCover.DolbeaultClosureOfRealPrimitive

/-!
# Recovering a real curvature potential from a local Dolbeault solution
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap Filter
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Twice the (0,1) differential of a complex-valued smooth function. -/
def antiHolomorphicFunctionDifferential (g : E → ℂ) (v : E) (x : E) : ℂ :=
  fderiv ℝ g x v + I * fderiv ℝ g x (I • v)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem fderiv_realPart {g : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => (g y).re) x v = (fderiv ℝ g x v).re := by
  change fderiv ℝ (reCLM ∘ g) x v = _
  rw [(reCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem fderiv_imaginaryPart {g : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => (g y).im) x v = (fderiv ℝ g x v).im := by
  change fderiv ℝ (imCLM ∘ g) x v = _
  rw [(imCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem exteriorDerivative_exactRealDifferential_eq_zero {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ f y)) x = 0 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hF : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiffAt_fderiv_complexPotential hf).differentiableAt_one
  have hSym := hf.isSymmSndFDerivAt (by norm_num)
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, extDeriv_covector_apply _ hF.hasFDerivAt]
  change H (v 0) (v 1) - H (v 1) (v 0) = 0
  exact sub_eq_zero.mpr (hSym.eq (v 0) (v 1))

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- If a real primitive's (0,1)-part is the Dolbeault differential
of a local complex function, the imaginary part is a real potential
for its exterior derivative. -/
theorem complexPotentialCurvature_eq_of_localDolbeaultSolution
    {α : E → E →L[ℝ] ℝ} {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ 2 g x)
    (hSolution : ∀ᶠ y in 𝓝 x, ∀ v,
      antiHolomorphicFunctionDifferential g v y = antiHolomorphicCovectorPart α v y) :
    extDeriv (complexPotentialOneForm (fun y => (g y).im)) x =
      extDeriv (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (α y)) x := by
  let a (y : E) := (g y).re
  let b (y : E) := (g y).im
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let dA := fun y => L (fderiv ℝ a y)
  have hNear : (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (α y)) =ᶠ[𝓝 x]
      fun y => dA y + complexPotentialOneForm b y := by
    filter_upwards [hSolution, hg.eventually (by norm_num)] with y hy hgy
    have hgy' : DifferentiableAt ℝ g y := hgy.differentiableAt (by norm_num)
    change L (α y) = L (fderiv ℝ a y) + L (complexPotentialCovector b y)
    rw [← map_add]
    congr 1
    ext v
    change α y v = fderiv ℝ a y v + -(fderiv ℝ b y (I • v))
    rw [fderiv_realPart hgy', fderiv_imaginaryPart hgy']
    have h := congrArg Complex.re (hy v)
    simp only [antiHolomorphicFunctionDifferential, antiHolomorphicCovectorPart, add_re,
      I_mul_re, ofReal_re, ofReal_im, neg_zero, add_zero] at h
    exact h.symm
  have ha : ContDiffAt ℝ 2 a x := reCLM.contDiff.contDiffAt.comp x hg
  have hb : ContDiffAt ℝ 2 b x := imCLM.contDiff.contDiffAt.comp x hg
  have hDa : DifferentiableAt ℝ dA x :=
    (L.hasFDerivAt.comp x (contDiffAt_fderiv_complexPotential ha).differentiableAt_one.hasFDerivAt).differentiableAt
  rw [hNear.extDeriv_eq, extDeriv_fun_add hDa (differentiableAt_complexPotentialOneForm hb)]
  have hda_zero : extDeriv dA x = 0 := exteriorDerivative_exactRealDifferential_eq_zero ha
  rw [hda_zero, zero_add]

end

end Uniruledness.AbelianCover
