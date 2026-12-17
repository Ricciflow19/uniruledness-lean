import Uniruledness.AbelianCover.CubicChartComplexEvaluations
import Mathlib.Analysis.Analytic.Constructions

/-!
# Evaluating regular functions in analytic cubic coordinates
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {A E : Type*} [CommRing A] [Algebra ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular function of the cubic root algebra evaluates
holomorphically whenever the base functions and the root coordinates do. -/
theorem cubicChartEvaluation_analyticAt {b : Fin 3 → A} (e : E → (CubicRootAlgebra b →ₐ[ℂ] ℂ))
    (x : E)
    (hBase : ∀ a : A, AnalyticAt ℂ (fun y => e y (algebraMap A (CubicRootAlgebra b) a)) x)
    (hRoot : ∀ i, AnalyticAt ℂ (fun y => e y (cubicRoot b i)) x) (u : CubicRootAlgebra b) :
    AnalyticAt ℂ (fun y => e y u) x := by
  let J := Ideal.span (Set.range (cubicRootRelation b))
  let q : MvPolynomial (Fin 3) A →ₐ[A] CubicRootAlgebra b := Ideal.Quotient.mkₐ A J
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective A J u
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h := q.commutes a
    change q (MvPolynomial.C a) = algebraMap A (CubicRootAlgebra b) a at h
    rw [h]
    exact hBase a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    exact hp.mul (hRoot i)

end

end Uniruledness.AbelianCover
