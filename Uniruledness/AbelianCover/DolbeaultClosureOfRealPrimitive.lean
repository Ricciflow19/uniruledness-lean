import Uniruledness.AbelianCover.CoordinateTwoFormPoincare
import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# The Dolbeault equation for a real primitive of a (1,1)-form
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev RealCovector := E →L[ℝ] ℝ

/-- Twice the (0,1)-part of a real one-form, evaluated on a tangent vector. -/
def antiHolomorphicCovectorPart (α : E → RealCovector (E := E)) (v : E) (x : E) : ℂ :=
  (α x v : ℂ) + I * (α x (I • v) : ℂ)

/-- The antisymmetrized (0,1) coefficient derivative of the (0,1)-part,
with the normalization inherited from the two unscaled projections. -/
def antiHolomorphicCovectorDifferential (α : E → RealCovector (E := E)) (x u v : E) : ℂ :=
  fderiv ℝ (antiHolomorphicCovectorPart α v) x u +
    I * fderiv ℝ (antiHolomorphicCovectorPart α v) x (I • u) -
    (fderiv ℝ (antiHolomorphicCovectorPart α u) x v +
      I * fderiv ℝ (antiHolomorphicCovectorPart α u) x (I • v))

private def antiHolomorphicEvaluation (v : E) : RealCovector (E := E) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v) +
    I • ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (I • v))

omit [IsScalarTower ℝ ℂ E] in
private theorem antiHolomorphicCovectorPart_fderiv {α : E → RealCovector (E := E)} {x : E}
    (hα : DifferentiableAt ℝ α x) (u v : E) :
    fderiv ℝ (antiHolomorphicCovectorPart α v) x u =
      (fderiv ℝ α x u v : ℂ) + I * (fderiv ℝ α x u (I • v) : ℂ) := by
  have h := (((antiHolomorphicEvaluation v).hasFDerivAt).comp x hα.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℂ => L u) h

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The (0,1)-part of a real primitive is Dolbeault closed whenever
the exterior derivative of the primitive has type (1,1). -/
theorem antiHolomorphicCovectorDifferential_eq_zero_of_typeOneOne
    {α : E → RealCovector (E := E)} {x : E} (hα : DifferentiableAt ℝ α x)
    (hType : ∀ u v : E,
      extDeriv (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (α y)) x ![I • u, I • v] =
        extDeriv (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (α y)) x ![u, v])
    (u v : E) : antiHolomorphicCovectorDifferential α x u v = 0 := by
  let D := fderiv ℝ α x
  let B (a b : E) := D a b - D b a
  have hJJ (a : E) : I • (I • a) = -a := by rw [← mul_smul, I_mul_I, neg_one_smul]
  have hInv (a b : E) : B (I • a) (I • b) = B a b := by
    have h := hType a b
    rw [extDeriv_covector_apply _ hα.hasFDerivAt, extDeriv_covector_apply _ hα.hasFDerivAt] at h
    exact h
  have hSwap : B (I • u) v + B u (I • v) = 0 := by
    have h := hInv u (I • v)
    rw [hJJ] at h
    change D (I • u) (-v) - D (-v) (I • u) = B u (I • v) at h
    rw [map_neg, map_neg, _root_.neg_apply] at h
    change (D (I • u) v - D v (I • u)) + B u (I • v) = 0
    linarith
  unfold antiHolomorphicCovectorDifferential
  rw [antiHolomorphicCovectorPart_fderiv hα, antiHolomorphicCovectorPart_fderiv hα,
    antiHolomorphicCovectorPart_fderiv hα, antiHolomorphicCovectorPart_fderiv hα]
  change
    (D u v : ℂ) + I * (D u (I • v) : ℂ) + I * ((D (I • u) v : ℂ) +
      I * (D (I • u) (I • v) : ℂ)) -
      ((D v u : ℂ) + I * (D v (I • u) : ℂ) + I * ((D (I • v) u : ℂ) +
        I * (D (I • v) (I • u) : ℂ))) = 0
  calc
    _ = ((B u v - B (I • u) (I • v) : ℝ) : ℂ) +
        I * ((B (I • u) v + B u (I • v) : ℝ) : ℂ) := by
      simp only [B, ofReal_sub, ofReal_add, mul_add, ← mul_assoc, I_mul_I]
      ring
    _ = 0 := by rw [hInv, sub_self, hSwap, ofReal_zero, mul_zero, add_zero]

end

end Uniruledness.AbelianCover
