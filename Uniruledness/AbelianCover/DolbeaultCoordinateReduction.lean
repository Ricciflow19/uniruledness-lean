import Mathlib.Analysis.Complex.Conformal
import Uniruledness.AbelianCover.DolbeaultSolutionCurvaturePotential

/-!
# Removing one solved component of a closed Dolbeault equation
-/

namespace Uniruledness.AbelianCover

open Complex Filter
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private def derivativeEvaluation (a : E) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ a + I • ContinuousLinearMap.apply ℝ ℂ (I • a)

private theorem antiFunctionDifferential_hasFDerivAt {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (a : E) :
    HasFDerivAt (antiHolomorphicFunctionDifferential g a)
      ((derivativeEvaluation a).comp (fderiv ℝ (fderiv ℝ g) x)) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  exact (derivativeEvaluation a).hasFDerivAt.comp x h.differentiableAt_one.hasFDerivAt

/-- Twice the antiholomorphic derivative of a C² function is
differentiable as a function of the base point. -/
theorem antiHolomorphicFunctionDifferential_differentiableAt {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (a : E) :
    DifferentiableAt ℝ (antiHolomorphicFunctionDifferential g a) x :=
  (antiFunctionDifferential_hasFDerivAt hg a).differentiableAt

private theorem antiFunctionDifferential_fderiv_apply {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (a b : E) :
    fderiv ℝ (antiHolomorphicFunctionDifferential g a) x b =
      fderiv ℝ (fderiv ℝ g) x b a + I * fderiv ℝ (fderiv ℝ g) x b (I • a) :=
  congrArg (fun D : E →L[ℝ] ℂ => D b) (antiFunctionDifferential_hasFDerivAt hg a).fderiv

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed antiholomorphic coefficient derivatives commute. -/
theorem antiHolomorphicFunctionDifferential_comm {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    antiHolomorphicFunctionDifferential (antiHolomorphicFunctionDifferential g v) u x =
      antiHolomorphicFunctionDifferential (antiHolomorphicFunctionDifferential g u) v x := by
  have hs := hg.isSymmSndFDerivAt (by norm_num)
  unfold antiHolomorphicFunctionDifferential
  change
    fderiv ℝ (antiHolomorphicFunctionDifferential g v) x u +
      I * fderiv ℝ (antiHolomorphicFunctionDifferential g v) x (I • u) =
    fderiv ℝ (antiHolomorphicFunctionDifferential g u) x v +
      I * fderiv ℝ (antiHolomorphicFunctionDifferential g u) x (I • v)
  rw [antiFunctionDifferential_fderiv_apply hg, antiFunctionDifferential_fderiv_apply hg,
    antiFunctionDifferential_fderiv_apply hg, antiFunctionDifferential_fderiv_apply hg,
    hs.eq u v, hs.eq (I • u) v, hs.eq u (I • v), hs.eq (I • u) (I • v)]
  ring

theorem antiHolomorphicFunctionDifferential_sub {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : E) :
    antiHolomorphicFunctionDifferential (fun y => f y - g y) a x =
      antiHolomorphicFunctionDifferential f a x - antiHolomorphicFunctionDifferential g a x := by
  change antiHolomorphicFunctionDifferential (f - g) a x = _
  simp only [antiHolomorphicFunctionDifferential, fderiv_sub hf hg, sub_apply]
  ring

/-- For a (0,1)-form with differentiable coefficients, record that
the two antiholomorphic derivatives agree in every pair of directions. -/
def DolbeaultOneClosedAt (a : E → E → ℂ) (x : E) : Prop :=
  ∀ u v, antiHolomorphicFunctionDifferential (fun y => a y v) u x =
    antiHolomorphicFunctionDifferential (fun y => a y u) v x

/-- A real primitive of a (1,1)-form yields a closed Dolbeault datum. -/
theorem dolbeaultOneClosedAt_of_realPrimitive {α : E → E →L[ℝ] ℝ} {x : E}
    (hα : DifferentiableAt ℝ α x)
    (hType : ∀ u v : E,
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (α y)) x ![I • u, I • v] =
        extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (α y)) x ![u, v]) :
    DolbeaultOneClosedAt (fun y v => antiHolomorphicCovectorPart α v y) x := by
  intro u v
  exact sub_eq_zero.mp (antiHolomorphicCovectorDifferential_eq_zero_of_typeOneOne hα hType u v)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtracting the antiholomorphic differential of a C² potential
preserves closure of the datum. -/
theorem DolbeaultOneClosedAt.sub_antiHolomorphicDifferential {a : E → E → ℂ} {g : E → ℂ} {x : E}
    (ha : DolbeaultOneClosedAt a x) (hd : ∀ v, DifferentiableAt ℝ (fun y => a y v) x)
    (hg : ContDiffAt ℝ 2 g x) :
    DolbeaultOneClosedAt (fun y v => a y v - antiHolomorphicFunctionDifferential g v y) x := by
  intro u v
  rw [antiHolomorphicFunctionDifferential_sub (hd v) (antiHolomorphicFunctionDifferential_differentiableAt hg v),
    antiHolomorphicFunctionDifferential_sub (hd u) (antiHolomorphicFunctionDifferential_differentiableAt hg u),
    ha u v, antiHolomorphicFunctionDifferential_comm hg u v]

set_option maxHeartbeats 3900000 in
set_option backward.isDefEq.respectTransparency false in
/-- After one coefficient of a closed datum vanishes on a
neighborhood, all coefficients have zero antiholomorphic derivative
in that direction. -/
theorem DolbeaultOneClosedAt.coefficients_antiDerivative_eq_zero
    {a : E → E → ℂ} {x e : E} (ha : DolbeaultOneClosedAt a x)
    (hZero : ∀ᶠ y in 𝓝 x, a y e = 0) (v : E) :
    antiHolomorphicFunctionDifferential (fun y => a y v) e x = 0 := by
  rw [ha e v]
  unfold antiHolomorphicFunctionDifferential
  have hEq : (fun y => a y e) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := hZero
  rw [hEq.fderiv_eq]
  have h : fderiv ℝ (fun _ : E => (0 : ℂ)) x = 0 := fderiv_const_apply 0
  rw [h, zero_apply, zero_apply, mul_zero, add_zero]

/-- On the complex line, vanishing of the antiholomorphic derivative
is the Cauchy–Riemann condition. -/
theorem differentiableAt_complex_of_antiHolomorphicDifferential_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hZero : antiHolomorphicFunctionDifferential f 1 z = 0) :
    DifferentiableAt ℂ f z := by
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf, ?_⟩
  change fderiv ℝ f z 1 + I * fderiv ℝ f z (I • (1 : ℂ)) = 0 at hZero
  rw [smul_eq_mul, mul_one] at hZero
  change fderiv ℝ f z I = I * fderiv ℝ f z 1
  calc
    fderiv ℝ f z I = I * fderiv ℝ f z 1 - I * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
      rw [mul_add, ← mul_assoc, I_mul_I]
      ring
    _ = _ := by rw [hZero, mul_zero, sub_zero]

end

end Uniruledness.AbelianCover
