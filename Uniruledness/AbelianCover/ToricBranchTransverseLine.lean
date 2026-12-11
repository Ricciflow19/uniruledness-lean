import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Analysis.Calculus.Deriv.Add
import Uniruledness.AbelianCover.ExplicitBranchChartValues
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# A transverse line of degree one for the branch divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

/-- The four finite branch coordinates on the slice of vertex chart 2. -/
def toricBranchLineOffsets : Fin 4 → ℂ := ![0, 1, 2, 5]

theorem toricBranchLineOffsets_injective : Function.Injective toricBranchLineOffsets := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [toricBranchLineOffsets] at h <;> decide

set_option maxHeartbeats 8000000 in
theorem toricBranchLine_affine_branch_value (b : Fin 4) (z : ℂ) :
    MvPolynomial.aeval (![0, 1, z] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 2 b) =
      z + toricBranchLineOffsets b := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (![0, 1, z] : Fin 3 → ℂ)).toRingHom
  change f (maximalChartRingEquiv ℂ 2 ((hBranchSection ℂ b).onChart 2)) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = (![0, 1, z] : Fin 3 → ℂ) j := MvPolynomial.aeval_X _ _
  simp only [hf]
  fin_cases b <;> simp [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
    toricBranchLineOffsets, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

set_option maxHeartbeats 8000000 in
theorem toricBranchLine_infinity_branch_value (b : Fin 4) (t : ℂ) :
    MvPolynomial.aeval (![0, t, t] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 7 b) =
      1 + toricBranchLineOffsets b * t := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (![0, t, t] : Fin 3 → ℂ)).toRingHom
  change f (maximalChartRingEquiv ℂ 7 ((hBranchSection ℂ b).onChart 7)) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = (![0, t, t] : Fin 3 → ℂ) j := MvPolynomial.aeval_X _ _
  simp only [hf]
  fin_cases b <;> simp [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
    toricBranchLineOffsets, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

/-- The affine line meets each branch divisor at its one prescribed point. -/
theorem toricBranchLine_affine_mem_divisor_iff (b : Fin 4) (z : ℂ) :
    toricComplexVertexMap 2 ![0, 1, z] ∈ toricComplexBranchDivisor b ↔
      z = -toricBranchLineOffsets b := by
  rw [toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2),
    toricBranchLine_affine_branch_value, add_eq_zero_iff_eq_neg]

/-- The affine points of intersection are simple and pairwise distinct,
with the branch section derivative equal to one in the slice parameter. -/
theorem toricBranchLine_affine_has_simple_branch_points (b : Fin 4) :
    (∀ c : Fin 4, toricComplexVertexMap 2 ![0, 1, -toricBranchLineOffsets b] ∈
      toricComplexBranchDivisor c ↔ c = b) ∧
    HasDerivAt (fun z : ℂ => MvPolynomial.aeval (![0, 1, z] : Fin 3 → ℂ)
      (hBranchPolynomialSection ℂ 2 b)) 1 (-toricBranchLineOffsets b) := by
  constructor
  · intro c
    rw [toricBranchLine_affine_mem_divisor_iff]
    exact ⟨fun h => (toricBranchLineOffsets_injective (neg_injective h)).symm, fun h => by rw [h]⟩
  · simp only [toricBranchLine_affine_branch_value]
    exact HasDerivAt.add_const (toricBranchLineOffsets b) (hasDerivAt_id _)

/-- The point of the second affine slice at infinity avoids all branches. -/
theorem toricBranchLine_infinity_mem_complement :
    toricComplexVertexMap 7 ![0, 0, 0] ∈ toricComplexBranchComplement := by
  rw [toricComplexBranchComplement_iff_avoids_divisors]
  intro b
  rw [toricComplexBranchDivisor_chart 7 _ (toricComplexVertexMap_schemePoint 7)]
  simpa only [toricBranchLine_infinity_branch_value, mul_zero, add_zero] using (one_ne_zero : (1 : ℂ) ≠ 0)

private abbrev lineOverlap := chartOverlap 2 7

private theorem rayOne_mem_lineOverlap : (1 : Fin 6) ∈ lineOverlap := by decide

private def lineOverlapMonomial (z : ℂ) (hz : z ≠ 0) :
    Multiplicative (characterMonoid lineOverlap) →* ℂ where
  toFun m := (if rayPairing 1 (m.toAdd : Character) = 0 then 1 else 0) *
    z ^ rayPairing 5 (m.toAdd : Character)
  map_one' := by
    change (if rayPairing 1 (0 : Character) = 0 then (1 : ℂ) else 0) * z ^ rayPairing 5 (0 : Character) = 1
    simp
  map_mul' x y := by
    let a := rayPairing 1 (x.toAdd : Character)
    let b := rayPairing 1 (y.toAdd : Character)
    have ha : 0 ≤ a := x.toAdd.property 1 rayOne_mem_lineOverlap
    have hb : 0 ≤ b := y.toAdd.property 1 rayOne_mem_lineOverlap
    change (if rayPairing 1 ((x.toAdd : Character) + (y.toAdd : Character)) = 0 then (1 : ℂ) else 0) *
      z ^ rayPairing 5 ((x.toAdd : Character) + (y.toAdd : Character)) = _
    rw [map_add, map_add, zpow_add₀ hz]
    change (if a + b = 0 then (1 : ℂ) else 0) *
      (z ^ rayPairing 5 (x.toAdd : Character) * z ^ rayPairing 5 (y.toAdd : Character)) =
        ((if a = 0 then 1 else 0) * z ^ rayPairing 5 (x.toAdd : Character)) *
          ((if b = 0 then 1 else 0) * z ^ rayPairing 5 (y.toAdd : Character))
    by_cases h₁ : a = 0 <;> by_cases h₂ : b = 0
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · have h : a + b ≠ 0 := by omega
      simp [h, h₁, h₂]

private def lineOverlapEvaluation (z : ℂ) (hz : z ≠ 0) : ChartRing ℂ lineOverlap →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (lineOverlapMonomial z hz) (fun _ _ => mul_comm _ _)

private theorem lineOverlapEvaluation_single (z : ℂ) (hz : z ≠ 0)
    (m : characterMonoid lineOverlap) (c : ℂ) :
    lineOverlapEvaluation z hz (AddMonoidAlgebra.single m c) =
      c * ((if rayPairing 1 (m : Character) = 0 then 1 else 0) * z ^ rayPairing 5 (m : Character)) :=
  AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ) (lineOverlapMonomial z hz)
    (fun _ _ => mul_comm _ _) m c

private def lineChartCoordinates (z : ℂ) (i : MaximalChart) : Fin 3 → ℂ :=
  if i = 2 then ![0, 1, z] else ![0, z⁻¹, z⁻¹]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lineOverlapEvaluation_comp (z : ℂ) (hz : z ≠ 0) (i : MaximalChart)
    (hi : i = 2 ∨ i = 7) (h : lineOverlap ⊆ chartFacets i) :
    (lineOverlapEvaluation z hz).comp (restrictChartRing ℂ h).toRingHom =
      (MvPolynomial.aeval (R := ℂ) (lineChartCoordinates z i)).toRingHom.comp
        (maximalChartRingEquiv ℂ i).toRingHom := by
  let e := maximalChartRingEquiv ℂ i
  let R := (lineOverlapEvaluation z hz).comp (restrictChartRing ℂ h).toRingHom
  let A : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (lineChartCoordinates z i)).toRingHom
  have hEval : R.comp e.symm.toRingHom = A := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change lineOverlapEvaluation z hz (restrictChartRing ℂ h (e.symm (algebraMap ℂ _ c))) =
        MvPolynomial.aeval (lineChartCoordinates z i) (MvPolynomial.C c)
      rw [e.symm.commutes, AlgHom.commutes, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
      change lineOverlapEvaluation z hz (AddMonoidAlgebra.single 0 c) = c
      rw [lineOverlapEvaluation_single]
      simp
    · intro k
      have hk : e.symm (MvPolynomial.X k) = chartCoordinateMonomial ℂ i k := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact (maximalChartRingEquiv_coordinateMonomial ℂ i k).symm
      change lineOverlapEvaluation z hz (restrictChartRing ℂ h (e.symm (MvPolynomial.X k))) =
        MvPolynomial.aeval (lineChartCoordinates z i) (MvPolynomial.X k)
      rw [hk, chartCoordinateMonomial, restrictChartRing_single, lineOverlapEvaluation_single, MvPolynomial.aeval_X]
      change 1 * ((if rayPairing 1 (dualCharacter i k) = 0 then 1 else 0) *
        z ^ rayPairing 5 (dualCharacter i k)) = lineChartCoordinates z i k
      rcases hi with rfl | rfl
      · have h₁ : rayPairing 1 (dualCharacter 2 k) = (![1, 0, 0] : Fin 3 → ℤ) k := by
          fin_cases k <;> decide
        have h₅ : rayPairing 5 (dualCharacter 2 k) = (![0, 0, 1] : Fin 3 → ℤ) k := by
          fin_cases k <;> decide
        rw [h₁, h₅]
        fin_cases k <;> norm_num [lineChartCoordinates]
      · have h₁ : rayPairing 1 (dualCharacter 7 k) = (![1, 0, 0] : Fin 3 → ℤ) k := by
          fin_cases k <;> decide
        have h₅ : rayPairing 5 (dualCharacter 7 k) = (![1, -1, -1] : Fin 3 → ℤ) k := by
          fin_cases k <;> decide
        rw [h₁, h₅]
        fin_cases k <;> norm_num [lineChartCoordinates, zpow_neg_one]
  apply RingHom.ext
  intro f
  have hAt := DFunLike.congr_fun hEval (e f)
  change R (e.symm (e f)) = A (e f) at hAt
  change R f = A (e f)
  simpa only [e.symm_apply_apply] using hAt

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lineChart_schemePoint_eq_overlap (z : ℂ) (hz : z ≠ 0) (i : MaximalChart)
    (hi : i = 2 ∨ i = 7) (h : lineOverlap ⊆ chartFacets i) :
    complexAffinePoint (lineChartCoordinates z i) ≫ hBranchPolynomialChart ℂ i =
      Spec.map (CommRingCat.ofHom (lineOverlapEvaluation z hz)) ≫ toricFaceInclusion ℂ (overlapFace 2 7) := by
  rw [← faceMap_comp_maximalChartInclusion ℂ (overlapFace 2 7) i h]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (lineChartCoordinates z i)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (maximalChartRingEquiv ℂ i).toRingHom) ≫ maximalChartInclusion ℂ i =
    Spec.map (CommRingCat.ofHom (lineOverlapEvaluation z hz)) ≫
      Spec.map (CommRingCat.ofHom (restrictChartRing ℂ h).toRingHom) ≫ maximalChartInclusion ℂ i
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, lineOverlapEvaluation_comp z hz i hi h]

/-- The two slices glue by reciprocal coordinates on the punctured line. -/
theorem toricBranchLine_vertexMap_overlap (z : ℂ) (hz : z ≠ 0) :
    toricComplexVertexMap 2 ![0, 1, z] = toricComplexVertexMap 7 ![0, z⁻¹, z⁻¹] := by
  have hA := lineChart_schemePoint_eq_overlap z hz 2 (.inl rfl) Finset.inter_subset_left
  have hB := lineChart_schemePoint_eq_overlap z hz 7 (.inr rfl) Finset.inter_subset_right
  have h : complexAffinePoint (![0, 1, z] : Fin 3 → ℂ) ≫ hBranchPolynomialChart ℂ 2 =
      complexAffinePoint (![0, z⁻¹, z⁻¹] : Fin 3 → ℂ) ≫ hBranchPolynomialChart ℂ 7 := by
    simpa [lineChartCoordinates] using hA.trans hB.symm
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
  apply Subtype.ext
  change complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap 2 ![0, 1, z]).val =
    complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap 7 ![0, z⁻¹, z⁻¹]).val
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint]
  exact congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ toricScheme ℂ => f ≫ toricProjectiveEmbedding ℂ) h

end

end Uniruledness.AbelianCover
