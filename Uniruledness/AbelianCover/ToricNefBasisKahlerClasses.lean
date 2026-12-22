import Uniruledness.AbelianCover.ToricNefBasisMetric

/-!
# Positive combinations of the three toric Cartier Chern classes are Kähler
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev A (i j : MaximalChart) (z : V) := fderiv ℂ ((C i).symm.trans (C j)) z

/-- The Chern-normalized real closed (1,1) representative of a nef
basis divisor. The Hermitian line-curvature convention uses -1/(4π). -/
def toricNefBasisChernForm (k : Fin 3) : closedChartTwoForms C A :=
  (1 / (4 * Real.pi) : ℝ) • toricNefBasisForm k

/-- The actual de Rham first Chern class of each nef basis line metric. -/
def toricNefBasisChernClass (k : Fin 3) : AtlasDeRhamTwo C A :=
  Submodule.Quotient.mk (toricNefBasisChernForm k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every strictly positive combination of P, Q and H admits a positive
closed (1,1) representative on the actual toric complex threefold. -/
theorem toricNefBasisChernClass_positiveCombination_mem_kahler (a : Fin 3 → ℝ) (ha : ∀ k, 0 < a k) :
    (∑ k : Fin 3, a k • toricNefBasisChernClass k) ∈ kahlerChartClasses C A := by
  let η := ∑ k : Fin 3, a k • toricNefBasisChernForm k
  have hOneOne : η ∈ realOneOneChartForms C A := by
    apply (realOneOneChartForms C A).sum_mem
    intro k _
    apply (realOneOneChartForms C A).smul_mem
    exact (realOneOneChartForms C A).smul_mem _ (toricNefBasisForm_mem_realOneOne k)
  have hPos (i : MaximalChart) (x : V) (_ : x ∈ (C i).target) : PositiveOnComplexLines (η.val i x) := by
    have hVal : η.val i x = ∑ k : Fin 3, (a k * (1 / (4 * Real.pi))) •
        hermitianLineCurvature (toricNefLocalDensity k i) x := by
      change (∑ k : Fin 3, a k • toricNefBasisChernForm k).val i x = _
      simp only [toricNefBasisChernForm,← mul_smul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,
        toricNefBasisForm_val]
    rw [hVal]
    exact toricNefLocalCurvature_positiveCombination i x _ (fun k => mul_pos (ha k) (by positivity))
  have hClass : (Submodule.Quotient.mk η : AtlasDeRhamTwo C A) = ∑ k : Fin 3, a k • toricNefBasisChernClass k := by
    change (Submodule.mkQ (exactChartTwoForms C A)) η = _
    rw [show η = ∑ k : Fin 3, a k • toricNefBasisChernForm k from rfl,_root_.map_sum]
    simp only [map_smul]
    rfl
  exact ⟨η,hOneOne,hPos,hClass⟩

end
end Uniruledness.AbelianCover
