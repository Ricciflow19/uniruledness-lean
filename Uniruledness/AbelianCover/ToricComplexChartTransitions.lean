import Uniruledness.AbelianCover.ToricComplexSimpleConnectedness
import Uniruledness.AppendixA.ComplexPolynomialCoordinates
import Uniruledness.AppendixA.ComplexProjectiveAnalyticTransitions

/-!
# Holomorphic transitions on the actual toric vertex charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev I := ToricHomogeneousIndex
private abbrev v (i : MaximalChart) : I := Sum.inl i
private abbrev J (i : MaximalChart) := {k : I // k ≠ v i}
private abbrev c (i : MaximalChart) := complexProjectiveCoordinateMap (v i)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual toric vertex charts cover the complex point space and
their coordinate transitions are holomorphic on the corresponding overlaps. -/
theorem toricComplexPoints_has_analytic_vertex_transitions :
    ∃ a : (i : MaximalChart) → V → toricComplexPoints,
      (∀ i, IsOpenEmbedding (a i)) ∧
      (∀ i z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ toricProjectiveEmbedding ℂ =
        complexProjectiveSchemePoint I (a i z).val) ∧
      (∀ q : toricComplexPoints, ∃ i, q ∈ range (a i)) ∧
      ∀ i j, ∃ t : V → V, ∀ z, a i z ∈ range (a j) → a j (t z) = a i z ∧ AnalyticAt ℂ t z := by
  choose a F G ha hPoint hRange hAmbient hInv using toricComplexPoints_has_vertex_polynomial_chart
  let X (i : MaximalChart) (z : V) (k : J i) := MvPolynomial.aeval z (F i k)
  let Y (i : MaximalChart) (z : J i → ℂ) (k : Fin 3) := MvPolynomial.aeval z (G i k)
  refine ⟨a, ha, hPoint, ?_, ?_⟩
  · intro q
    obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart q
    exact ⟨i, (congrArg (fun U => q ∈ U) (hRange i)).mpr hi⟩
  · intro i j
    let R := complexProjectiveCoordinateTransition (v i) (v j)
    let t := Y j ∘ R ∘ X i
    refine ⟨t, ?_⟩
    intro z hz
    obtain ⟨y, hy⟩ := hz
    have hProj : c i (X i z) = c j (X j y) :=
      (hAmbient i z).symm.trans ((congrArg Subtype.val hy.symm).trans (hAmbient j y))
    have hNZ : complexProjectiveChartVector (v i) (X i z) (v j) ≠ 0 :=
      (complexProjectiveCoordinateMap_mem_range_iff (v i) (v j) (X i z)).mp ⟨X j y, hProj.symm⟩
    have hR : R (X i z) = X j y := (complexProjectiveCoordinateMap_isOpenEmbedding (v j)).injective
      ((complexProjectiveCoordinateMap_change (v i) (v j) (X i z) hNZ).trans hProj)
    have hT : t z = y := by
      change Y j (R (X i z)) = y
      rw [hR]
      exact hInv j y
    have hX : AnalyticAt ℂ (X i) z := AnalyticAt.pi (fun k => complexPolynomial_analyticAt (F i k) z)
    have hY : AnalyticAt ℂ (Y j) (R (X i z)) :=
      AnalyticAt.pi (fun k => complexPolynomial_analyticAt (G j k) (R (X i z)))
    have hR' : AnalyticAt ℂ R (X i z) :=
      complexProjectiveCoordinateTransition_analyticAt (v i) (v j) (X i z) hNZ
    refine ⟨(congrArg (a j) hT).trans hy, ?_⟩
    exact AnalyticAt.comp (f := R ∘ X i) (g := Y j) (x := z) hY (hR'.comp hX)

end

end Uniruledness.AbelianCover
