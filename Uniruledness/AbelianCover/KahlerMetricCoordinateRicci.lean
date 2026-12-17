import Uniruledness.AbelianCover.ComplexMatrixCurvatureCompatibility
import Uniruledness.AbelianCover.HermitianConnectionSmoothness
import Uniruledness.AbelianCover.KahlerDeterminantRicciFormula
import Uniruledness.AbelianCover.KahlerMetricMatrixRicciTrace

/-!
# The Ricci form of a Kähler metric in coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ

omit [DecidableEq I] in
private theorem fderiv_eq_hermitianDerivativeMatrix (H : V → Mat) (x w : V)
    (hH : DifferentiableAt ℝ H x) :
    fderiv ℝ H x w = hermitianDerivativeMatrix H x w := by
  ext i j
  exact (matrixFDeriv_entry_apply i j hH).symm

omit [DecidableEq I] in
private theorem localComplexConnectionCurvature_swap (A : V → V → Mat) (x u v : V) :
    localComplexConnectionCurvature A x u v = -localComplexConnectionCurvature A x v u := by
  unfold localComplexConnectionCurvature
  abel

/-- The Ricci form of a local positive Hermitian metric with closed
associated form is the logarithmic determinant curvature. The
unitary frame uses the metric at the point. -/
theorem kahlerMetricCoordinateRicciForm_eq_neg_half_logDeterminantCurvature
    (H : V → Mat) (form : V → V [⋀^Fin 2]→L[ℝ] ℝ) (x u v : V)
    (hH : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z)
    (hPos : ∀ᶠ z in 𝓝 x, (H z).PosDef)
    (hClosed : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ form z ∧ extDeriv form z = 0)
    (hForm : ∀ᶠ z in 𝓝 x, ∀ i j : I, ∀ a b : ℂ,
      form z ![Pi.single i a, Pi.single j b] = (star a * H z i j * b).im) :
    let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) x
    let K := extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x ![u, v]
    letI : NormedAddCommGroup V := (H x).toNormedAddCommGroup hPos.self_of_nhds
    letI : SeminormedAddCommGroup V := (H x).toSeminormedAddCommGroup hPos.self_of_nhds.posSemidef
    letI : InnerProductSpace ℂ V := (H x).toInnerProductSpace hPos.self_of_nhds.posSemidef
    ∀ b : OrthonormalBasis I ℂ V,
      kahlerRealRicciContraction b (fun a c => (R a c).mulVecLin) (Complex.I • u) v = -K / 2 := by
  let A := kahlerCoordinateMatrixConnection H
  let R := localComplexConnectionCurvature A x
  have hA (w : V) : DifferentiableAt ℝ (fun z => A z w) x :=
    kahlerCoordinateMatrixConnection_differentiableAt H x w hH
      (hPos.mono (fun _ hz => (Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit))
  have hEntries : ∀ᶠ z in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (fun p => H p i j) z :=
    hH.mono (fun _ hz i j => matrixEntry_contDiffAt i j hz)
  have hC : ∀ᶠ z in 𝓝 x, ∀ w, fderiv ℝ H z w = (A z w)ᴴ * H z + H z * A z w := by
    filter_upwards [hH, hEntries, hPos, hPos.eventually_nhds] with z hz he hp hpNear
    intro w
    rw [fderiv_eq_hermitianDerivativeMatrix H z w (hz.differentiableAt (by norm_num))]
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
    exact (hermitianMatrixPartial_metricCompatibility H z w
      (fun i j => (he i j).differentiableAt (by norm_num))
      (hpNear.mono (fun _ h => h.isHermitian)) hu).symm
  have hT : ∀ᶠ z in 𝓝 x, ∀ p q, A z p *ᵥ q = A z q *ᵥ p := by
    filter_upwards [hEntries, hPos.eventually_nhds, hClosed, hForm.eventually_nhds] with z he hp hc hf
    exact hermitianMatrixPartial_connection_torsionFree_of_closedForm H form z
      (fun i j => (he i j).differentiableAt (by norm_num))
      (hp.mono (fun _ h => h.isHermitian)) hc.1 hf hc.2
  have hTrace := kahlerMatrixCurvature_imTrace_eq_half_logDeterminantCurvature H x u v hEntries hPos hA
  have hRicci := kahlerMetricMatrixRicciForm_eq_neg_imaginaryTrace (H x) hPos.self_of_nhds R
    (localComplexConnectionCurvature_swap A x)
    (fun a b => localComplexConnectionCurvature_metric_skew A H x a b hH.self_of_nhds hA hC)
    (fun a b c => localComplexConnectionCurvature_bianchi A x a b c hA hT) u v
  dsimp only
  intro b
  exact (hRicci b).trans ((congrArg Neg.neg hTrace).trans (neg_div _ _).symm)

end

end Uniruledness.AbelianCover
