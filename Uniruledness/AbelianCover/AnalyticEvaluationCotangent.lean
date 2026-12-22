import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The derivative of analytic evaluation of regular functions
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R E : Type*} [CommRing R] [Algebra ℂ R]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (e : E → R →ₐ[ℂ] ℂ) (x : E)
  (h : ∀ a : R, AnalyticAt ℂ (fun y => e y a) x)

private theorem evaluationModule_scalarTower (v : R →ₐ[ℂ] ℂ) :
    letI := Module.compHom (E →L[ℂ] ℂ) v.toRingHom
    IsScalarTower ℂ R (E →L[ℂ] ℂ) := by
  letI := Module.compHom (E →L[ℂ] ℂ) v.toRingHom
  refine ⟨fun c a F => ?_⟩
  change v (c • a) • F = c • (v a • F)
  rw [map_smul, smul_eq_mul, mul_smul]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Differentiating an analytic family of algebra evaluations gives a
derivation into the cotangent space at the selected point. Scalars act
on cotangent vectors by their value at that point. -/
def analyticEvaluationDerivation :
    letI := Module.compHom (E →L[ℂ] ℂ) (e x).toRingHom
    Derivation ℂ R (E →L[ℂ] ℂ) := by
  letI := Module.compHom (E →L[ℂ] ℂ) (e x).toRingHom
  refine
    { toFun := fun a => fderiv ℂ (fun y => e y a) x
      map_add' := ?_
      map_smul' := ?_
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · intro a b
    simp only [map_add]
    exact fderiv_fun_add (h a).differentiableAt (h b).differentiableAt
  · intro c a
    simp only [map_smul, RingHom.id_apply]
    exact fderiv_const_smul (h a).differentiableAt c
  · change fderiv ℂ (fun y => e y 1) x = 0
    simp only [map_one, fderiv_const_apply]
  · intro a b
    change fderiv ℂ (fun y => e y (a * b)) x =
      e x a • fderiv ℂ (fun y => e y b) x + e x b • fderiv ℂ (fun y => e y a) x
    simp only [map_mul]
    exact fderiv_fun_mul (h a).differentiableAt (h b).differentiableAt

/-- Evaluation of algebraic cotangent vectors as complex analytic
cotangent vectors in the chart. -/
def analyticEvaluationCotangent :
    letI := Module.compHom (E →L[ℂ] ℂ) (e x).toRingHom
    Ω[R⁄ℂ] →ₗ[R] (E →L[ℂ] ℂ) := by
  letI := Module.compHom (E →L[ℂ] ℂ) (e x).toRingHom
  letI := evaluationModule_scalarTower (E := E) (e x)
  exact (analyticEvaluationDerivation e x h).liftKaehlerDifferential

/-- The comparison sends the algebraic differential of a regular
function to the derivative of its analytic evaluation. -/
theorem analyticEvaluationCotangent_D (a : R) :
    analyticEvaluationCotangent e x h (KaehlerDifferential.D ℂ R a) =
      fderiv ℂ (fun y => e y a) x := by
  letI := Module.compHom (E →L[ℂ] ℂ) (e x).toRingHom
  letI := evaluationModule_scalarTower (E := E) (e x)
  exact Derivation.liftKaehlerDifferential_comp_D (analyticEvaluationDerivation e x h) a

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends the logarithmic differential of a regular
unit to the derivative of its evaluation divided by its value. -/
theorem analyticEvaluationCotangent_unit_dlog (u : Rˣ) :
    analyticEvaluationCotangent e x h ((↑u⁻¹ : R) • KaehlerDifferential.D ℂ R (u : R)) =
      (e x (u : R))⁻¹ • fderiv ℂ (fun y => e y (u : R)) x := by
  letI := Module.compHom (E →L[ℂ] ℂ) (e x).toRingHom
  rw [map_smul, analyticEvaluationCotangent_D]
  change e x (↑u⁻¹ : R) • fderiv ℂ (fun y => e y (u : R)) x = _
  have hu : e x (↑u⁻¹ : R) = (e x (u : R))⁻¹ :=
    Units.val_inv_eq_inv_val (Units.map (e x).toMonoidHom u)
  rw [hu]

end

end Uniruledness.AbelianCover
