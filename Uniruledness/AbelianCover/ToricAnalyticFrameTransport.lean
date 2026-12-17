import Uniruledness.AbelianCover.ToricAnalyticFrameLaurentSupport
import Uniruledness.AbelianCover.ToricComplexCartierCocycle

/-!
# Holomorphic transport of the Cartier frames on toric intersections
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- Write the same base point in another vertex chart. -/
def toricAnalyticVertexCoordinates (i j : MaximalChart) (z : V) : V :=
  toricComplexVertexChart j (toricComplexVertexMap i z)

/-- Transport a scalar local Cartier coefficient from chart `j` into chart `i`. -/
def toricAnalyticTransportFrame (d : InvariantDivisor) (i j : MaximalChart) (g : V → ℂ) (z : V) : ℂ :=
  (toricComplexDivisorFrameChange d i j z)⁻¹ * g (toricAnalyticVertexCoordinates i j z)

theorem toricAnalyticVertexCoordinates_spec (i j : MaximalChart) (J : Finset MaximalChart)
    (hj : j ∈ J) {z : V} (hz : z ∈ puncturedCoordinates (toricCechPuncturedCoordinates i J)) :
    toricComplexVertexMap j (toricAnalyticVertexCoordinates i j z) = toricComplexVertexMap i z ∧
      z ∈ ((toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)).source ∧
      toricAnalyticVertexCoordinates i j z ∈ puncturedCoordinates (toricCechPuncturedCoordinates j J) := by
  have hI := (toricComplexVertexMap_mem_analyticCech_intersection i J z).2 hz
  have hJ : toricComplexVertexMap i z ∈ (toricComplexVertexChart j).source :=
    (Finset.inf_le (f := toricAnalyticVertexOpen) hj) hI
  have he := (toricComplexVertexChart j).left_inv hJ
  change toricComplexVertexMap j (toricAnalyticVertexCoordinates i j z) = _ at he
  refine ⟨he, ⟨?_, hJ⟩, (toricComplexVertexMap_mem_analyticCech_intersection j J _).1 (he.symm ▸ hI)⟩
  rw [← (toricComplexVertexChart_apply_vertexMap i z)]
  exact (toricComplexVertexChart i).map_source ((toricComplexVertexChart_source i).symm ▸ mem_range_self z)

theorem toricCechPuncturedCoordinates_mono (i : MaximalChart)
    {J J' : Finset MaximalChart} (h : J ⊆ J') :
    puncturedCoordinates (toricCechPuncturedCoordinates i J') ⊆
      puncturedCoordinates (toricCechPuncturedCoordinates i J) := by
  intro z hz
  apply (toricComplexVertexMap_mem_analyticCech_intersection i J z).1
  have hInf : J'.inf toricAnalyticVertexOpen ≤ J.inf toricAnalyticVertexOpen :=
    Finset.le_inf fun _ hj => Finset.inf_le (h hj)
  exact hInf ((toricComplexVertexMap_mem_analyticCech_intersection i J' z).2 hz)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAnalyticTransportFrame_differentiableOn
    (d : InvariantDivisor) (i j : MaximalChart) (J : Finset MaximalChart)
    (hj : j ∈ J) {g : V → ℂ}
    (hg : DifferentiableOn ℂ g (puncturedCoordinates (toricCechPuncturedCoordinates j J))) :
    DifferentiableOn ℂ (toricAnalyticTransportFrame d i j g)
      (puncturedCoordinates (toricCechPuncturedCoordinates i J)) := by
  have ht := fun z hz => toricAnalyticVertexCoordinates_spec i j J hj (z := z) hz
  apply DifferentiableOn.mul
  · intro z hz
    obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation
      i j z (toricAnalyticVertexCoordinates i j z) (ht z hz).1.symm
    obtain ⟨hA, hEq⟩ := toricComplexDivisorFrameChange_eq_evaluation d i j z e he
    have hNZ : toricComplexDivisorFrameChange d i j z ≠ 0 := by
      rw [hEq]
      exact inv_ne_zero (((divisorUnitCocycle ℂ d).unit i j).isUnit.map e).ne_zero
    exact (hA.inv hNZ).differentiableAt.differentiableWithinAt
  · apply hg.comp
    · intro z hz
      exact (toricComplexVertexChart_transition_analyticAt i j z (ht z hz).2.1).differentiableAt.differentiableWithinAt
    · exact fun z hz => (ht z hz).2.2

private def characterValue (i : MaximalChart) (z : V) (m : Character) : ℂ :=
  ∏ t : Fin 3, z t ^ chartCoordinates i m t

private theorem characterValue_add (i : MaximalChart) (z : V) (hz : ∀ p, z p ≠ 0)
    (m n : Character) :
    characterValue i z (m + n) = characterValue i z m * characterValue i z n := by
  unfold characterValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rw [show chartCoordinates i (m + n) t = chartCoordinates i m t + chartCoordinates i n t from
    map_add (rayPairing (chartFacet i t)) m n, zpow_add₀ (hz t)]

private theorem normalize_eq_characterValue (d : InvariantDivisor) (i : MaximalChart)
    (f : V → ℂ) (z : V) :
    toricAnalyticNormalizeFrame d i f z =
      characterValue i (toricMonomialMap (toricVertexChangeExponents 0 i) z) (-divisorLocalCharacter d i) *
        f (toricMonomialMap (toricVertexChangeExponents 0 i) z) := by
  rw [toricAnalyticNormalizeFrame, characterValue, Fin.prod_univ_three, smul_eq_mul]
  simp only [toricLaurentMonomial, toricLaurentExponentEquiv]
  congr 1
  change _ ^ (-(chartCoordinates i (divisorLocalCharacter d i)) 0) *
    _ ^ (-(chartCoordinates i (divisorLocalCharacter d i)) 1) *
    _ ^ (-(chartCoordinates i (divisorLocalCharacter d i)) 2) = _
  simp only [chartCoordinates, map_neg]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The holomorphic transport cancels exactly with the change to the common Laurent frame. -/
theorem toricAnalyticNormalizeFrame_transport
    (d : InvariantDivisor) (i j : MaximalChart) (g : V → ℂ) (z : V)
    (hz : z ∈ puncturedCoordinates (Finset.univ : Finset (Fin 3))) :
    toricAnalyticNormalizeFrame d i (toricAnalyticTransportFrame d i j g) z =
      toricAnalyticNormalizeFrame d j g z := by
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  let y := toricMonomialMap (toricVertexChangeExponents 0 j) z
  have hx := toricVertexMonomialChange_ne_zero 0 i (fun t => hz t (Finset.mem_univ _))
  have hXY : toricComplexVertexMap i x = toricComplexVertexMap j y :=
    (toricComplexVertexMap_monomial_change 0 i z (fun t => hz t (Finset.mem_univ _))).trans
      (toricComplexVertexMap_monomial_change 0 j z (fun t => hz t (Finset.mem_univ _))).symm
  have hY : toricAnalyticVertexCoordinates i j x = y := by
    unfold toricAnalyticVertexCoordinates
    rw [hXY, toricComplexVertexChart_apply_vertexMap]
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation i j x y hXY
  have hUnit : (toricComplexDivisorFrameChange d i j x)⁻¹ =
      characterValue i x (divisorLocalCharacter d i - divisorLocalCharacter d j) := by
    rw [(toricComplexDivisorFrameChange_eq_evaluation d i j x e he).2, inv_inv]
    simp only [divisorUnitCocycle, divisorTransition, characterUnit_val]
    rw [toricComplexOverlapEvaluation_single i j x hx e he, one_mul]
    rfl
  have hChange : characterValue j y (-divisorLocalCharacter d j) =
      characterValue i x (-divisorLocalCharacter d j) := by
    rw [toricComplexVertexMap_eq_monomial i j x y hx hXY]
    exact toricLaurentChartMonomial_change i j x hx _
  rw [normalize_eq_characterValue, normalize_eq_characterValue]
  change characterValue i x _ * ((toricComplexDivisorFrameChange d i j x)⁻¹ *
    g (toricAnalyticVertexCoordinates i j x)) = characterValue j y _ * g y
  rw [hY, hUnit, hChange, ← mul_assoc, ← characterValue_add i x hx]
  congr 2
  abel

theorem toricAnalyticNormalizeFrame_mul (d d' : InvariantDivisor) (i : MaximalChart)
    (f g : V → ℂ) (z : V) (hz : z ∈ puncturedCoordinates (Finset.univ : Finset (Fin 3))) :
    toricAnalyticNormalizeFrame (d + d') i (f * g) z =
      toricAnalyticNormalizeFrame d i f z * toricAnalyticNormalizeFrame d' i g z := by
  simp only [normalize_eq_characterValue, divisorLocalCharacter_add, neg_add,
    characterValue_add i _ (toricVertexMonomialChange_ne_zero 0 i (fun t => hz t (Finset.mem_univ _))),
    Pi.mul_apply]
  ring

end

end Uniruledness.AbelianCover
