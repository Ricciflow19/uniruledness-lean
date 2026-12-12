import Uniruledness.AbelianCover.KahlerRicciCurvatureTrace
import Uniruledness.AbelianCover.LocalComplexConnectionCurvature
import Uniruledness.AbelianCover.HermitianTraceConnection
import Uniruledness.AbelianCover.PositiveHermitianDeterminant

/-!
# The Kähler determinant expression for the Ricci form
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]

section MatrixTrace

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The imaginary trace of the Hermitian matrix curvature is half the
conjugate exterior derivative of the logarithmic determinant. -/
theorem kahlerMatrixCurvature_imTrace_eq_half_logDeterminantCurvature
    (H : E → Matrix I I ℂ) (x u v : E)
    (hSmooth : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (fun w => H w i j) y)
    (hMetric : ∀ᶠ y in 𝓝 x, (H y).PosDef) :
    let A (y w : E) := (H y)⁻¹ * hermitianMatrixPartial H y w
    (∀ w, DifferentiableAt ℝ (fun y => A y w) x) →
    (localComplexConnectionCurvature A x u v).trace.im =
      extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x ![u, v] / 2 := by
  let A (y w : E) := (H y)⁻¹ * hermitianMatrixPartial H y w
  let f (y : E) := Real.log (H y).det.re
  change (∀ w, DifferentiableAt ℝ (fun y => A y w) x) →
    (localComplexConnectionCurvature A x u v).trace.im = extDeriv (complexPotentialOneForm f) x ![u, v] / 2
  intro hA
  have hf : ContDiffAt ℝ 2 f x :=
    logPositiveHermitianDeterminant_contDiffAt hSmooth.self_of_nhds hMetric.self_of_nhds
  have hHermitian : ∀ᶠ y in 𝓝 x, (H y).IsHermitian := hMetric.mono (fun _ hy => hy.isHermitian)
  have hTrace : ∀ᶠ y in 𝓝 x, ∀ w, complexPotentialOneForm f y (fun _ => w) =
      2 * (A y w).trace.im := by
    filter_upwards [hSmooth, hMetric, hHermitian.eventually_nhds] with y hy hPos hHerm
    intro w
    exact complexPotentialOneForm_logHermitianDeterminant_apply H y w
      (fun i j => (hy i j).differentiableAt (by norm_num)) hHerm (positiveHermitianDeterminant_re_pos hPos)
  have hDerivative := localComplexConnectionCurvature_imTrace A (complexPotentialOneForm f) x u v
    (differentiableAt_complexPotentialOneForm hf) hA hTrace
  exact (eq_div_iff (by norm_num)).mpr (by simpa only [mul_comm] using hDerivative.symm)

end MatrixTrace

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- If the complex curvature matrix of a Kähler connection is read
in a holomorphic coordinate frame, its real Ricci form is
`-ddᶜ log(det H) / 2`. The contraction uses a unitary frame at the
point, which may differ from the coordinate frame. -/
theorem kahlerRicciForm_eq_neg_half_logDeterminantCurvature
    (b : OrthonormalBasis I ℂ E) (c : Module.Basis I ℂ E)
    (R : E → E → E →ₗ[ℂ] E)
    (H : E → Matrix I I ℂ) (x u v : E)
    (hSmooth : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (fun w => H w i j) y)
    (hMetric : ∀ᶠ y in 𝓝 x, (H y).PosDef)
    (hFirst : ∀ a b c d, kahlerCovariantCurvature R a b c d = -kahlerCovariantCurvature R b a c d)
    (hLast : ∀ a b c d, kahlerCovariantCurvature R a b c d = -kahlerCovariantCurvature R a b d c)
    (hBianchi : ∀ a b c d, kahlerCovariantCurvature R a b c d +
      kahlerCovariantCurvature R b c a d + kahlerCovariantCurvature R c a b d = 0) :
    let A (y w : E) := (H y)⁻¹ * hermitianMatrixPartial H y w
    (∀ w, DifferentiableAt ℝ (fun y => A y w) x) →
    LinearMap.toMatrix c c (R u v) = localComplexConnectionCurvature A x u v →
    kahlerRealRicciContraction b R (Complex.I • u) v =
      -extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x ![u, v] / 2 := by
  let A (y w : E) := (H y)⁻¹ * hermitianMatrixPartial H y w
  let f (y : E) := Real.log (H y).det.re
  change (∀ w, DifferentiableAt ℝ (fun y => A y w) x) →
    LinearMap.toMatrix c c (R u v) = localComplexConnectionCurvature A x u v →
    kahlerRealRicciContraction b R (Complex.I • u) v = -extDeriv (complexPotentialOneForm f) x ![u, v] / 2
  intro hA hCurvature
  rw [kahlerRicciForm_eq_neg_imaginaryCurvatureTrace b R hFirst hLast hBianchi,
    LinearMap.trace_eq_matrix_trace ℂ c, hCurvature]
  have hTrace := kahlerMatrixCurvature_imTrace_eq_half_logDeterminantCurvature H x u v hSmooth hMetric hA
  exact (congrArg Neg.neg hTrace).trans (neg_div _ _).symm

end

end Uniruledness.AbelianCover
