import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Analytic families of operators from finitely many columns
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {ι E W : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The continuous operator with the given columns in the coordinate basis. -/
def finiteColumnOperator (a : ι → W) : (ι → ℂ) →L[ℂ] W :=
  (Fintype.linearCombination ℂ a).toContinuousLinearMap

theorem finiteColumnOperator_apply (a : ι → W) (v : ι → ℂ) :
    finiteColumnOperator a v = ∑ j, v j • a j := by
  change Fintype.linearCombination ℂ a v = _
  rw [Fintype.linearCombination_apply]

set_option maxHeartbeats 2300000 in
/-- A finite collection of analytic columns defines an analytic
operator-valued function. -/
theorem analyticAt_finiteColumnOperator [FiniteDimensional ℂ W] {a : E → ι → W} {x : E}
    (ha : ∀ j, AnalyticAt ℂ (fun y => a y j) x) :
    AnalyticAt ℂ (fun y => finiteColumnOperator (a y)) x := by
  let L : (ι → W) →ₗ[ℂ] ((ι → ℂ) →L[ℂ] W) :=
    { toFun := finiteColumnOperator
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        simp only [finiteColumnOperator_apply, add_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro t u
        apply ContinuousLinearMap.ext
        intro w
        simp only [finiteColumnOperator_apply, smul_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl (fun j _ => smul_comm (w j) t (u j)) }
  exact (L.toContinuousLinearMap.analyticAt (a x)).comp (f := a) (AnalyticAt.pi ha)

end

end Uniruledness.AbelianCover
