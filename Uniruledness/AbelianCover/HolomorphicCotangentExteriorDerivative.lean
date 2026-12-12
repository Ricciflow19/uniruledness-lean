import Uniruledness.AbelianCover.ComplexCoordinateRegularity
import Uniruledness.AbelianCover.CoordinateTwoFormPoincare
import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf

/-!
# Smoothness and exterior derivative of holomorphic cotangent sections
-/

namespace Uniruledness.AbelianCover

open Complex TopologicalSpace ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {M J : Type} [TopologicalSpace M] {n : ℕ}
variable (c : J → OpenPartialHomeomorph M (Fin n → ℂ))

/-- Holomorphic chart coefficients are smooth on the part of the chart
where the section is defined. -/
theorem holomorphicCotangentCoordinates_contDiffOn
    (U : Opens M) (b : holomorphicCotangentSections c U) (i : J) :
    ContDiffOn ℝ ∞ (holomorphicCotangentCoordinates c U b i) (cotangentChartDomain c U i) :=
  contDiffOn_real_of_complexDifferentiableOn (cotangentChartDomain_open c U i)
    (holomorphicCotangentCoordinates_differentiableOn c U b i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Postcomposition with a real linear functional sends complex
covectors to real covectors. -/
def complexCovectorRealComponent (P : ℂ →L[ℝ] ℝ) : (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E ℂ ℝ) P).comp (ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ)

@[simp]
theorem complexCovectorRealComponent_apply (P : ℂ →L[ℝ] ℝ)
    (A : E →L[ℂ] ℂ) (v : E) :
    complexCovectorRealComponent P A v = P (A v) :=
  rfl

/-- The real one-form obtained by applying a real component to a complex
covector field. -/
def complexCovectorRealOneForm (P : ℂ →L[ℝ] ℝ) (b : E → E →L[ℂ] ℂ) (x : E) :
    E [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ E ℝ (0 : Fin 1) (complexCovectorRealComponent P (b x))

/-- The real and imaginary components of the exterior derivative
of a holomorphic one-form are anti-invariant under the complex structure. -/
theorem extDeriv_complexCovectorRealOneForm_antiInvariant
    (P : ℂ →L[ℝ] ℝ) {b : E → E →L[ℂ] ℂ} {x : E}
    (hb : DifferentiableAt ℂ b x) (v w : E) :
    extDeriv (complexCovectorRealOneForm P b) x ![I • v, I • w] =
      -extDeriv (complexCovectorRealOneForm P b) x ![v, w] := by
  let B := complexCovectorRealComponent (E := E) P
  let D := fderiv ℂ b x
  have h : HasFDerivAt (fun y => B (b y)) (B.comp (D.restrictScalars ℝ)) x :=
    B.hasFDerivAt.comp x (hb.hasFDerivAt.restrictScalars ℝ)
  change extDeriv (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (B (b y))) x ![I • v, I • w] =
      -extDeriv (fun y => ofSubsingleton ℝ E ℝ (0 : Fin 1) (B (b y))) x ![v, w]
  rw [extDeriv_covector_apply _ h, extDeriv_covector_apply _ h]
  change P (D (I • v) (I • w)) - P (D (I • w) (I • v)) = -(P (D v w) - P (D w v))
  simp only [map_smul, _root_.smul_apply, smul_smul, I_mul_I, neg_one_smul, map_neg]
  abel

end

end Uniruledness.AbelianCover
