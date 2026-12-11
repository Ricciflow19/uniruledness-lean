import Mathlib.Algebra.MonoidAlgebra.Lift
import Uniruledness.AbelianCover.NormalizationCompactComplexPoints
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AppendixA.ToricOpens
import Uniruledness.AppendixA.ToricVertexMonomials

/-!
# Ordinary coordinate transition at the exceptional wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev S := (overlapFace 4 5).val

/-- In the charts adjacent to the exceptional wall, the axis is inverted
and the other two coordinates acquire the corresponding wall exponents. -/
def toricExceptionalWallTransition (v : V) : V :=
  ![v 0 * v 2 ^ 2, v 1 * (v 2)⁻¹, (v 2)⁻¹]

private theorem exceptionalWallOverlap_zero : (0 : Fin 6) ∈ S := by decide
private theorem exceptionalWallOverlap_two : (2 : Fin 6) ∈ S := by decide

private def exceptionalWallOverlapMonomial (v : V) (hv : v 2 ≠ 0) :
    Multiplicative (characterMonoid S) →* ℂ where
  toFun m := v 0 ^ (rayPairing 0 (m.toAdd : Character)).toNat *
    v 1 ^ (rayPairing 2 (m.toAdd : Character)).toNat * v 2 ^ rayPairing 3 (m.toAdd : Character)
  map_one' := by
    change v 0 ^ (rayPairing 0 (0 : Character)).toNat *
      v 1 ^ (rayPairing 2 (0 : Character)).toNat * v 2 ^ rayPairing 3 (0 : Character) = 1
    simp
  map_mul' x y := by
    have hx₀ := x.toAdd.property 0 exceptionalWallOverlap_zero
    have hy₀ := y.toAdd.property 0 exceptionalWallOverlap_zero
    have hx₂ := x.toAdd.property 2 exceptionalWallOverlap_two
    have hy₂ := y.toAdd.property 2 exceptionalWallOverlap_two
    change v 0 ^ (rayPairing 0 ((x.toAdd : Character) + (y.toAdd : Character))).toNat *
      v 1 ^ (rayPairing 2 ((x.toAdd : Character) + (y.toAdd : Character))).toNat *
      v 2 ^ rayPairing 3 ((x.toAdd : Character) + (y.toAdd : Character)) =
        (v 0 ^ (rayPairing 0 (x.toAdd : Character)).toNat * v 1 ^ (rayPairing 2 (x.toAdd : Character)).toNat *
          v 2 ^ rayPairing 3 (x.toAdd : Character)) *
        (v 0 ^ (rayPairing 0 (y.toAdd : Character)).toNat * v 1 ^ (rayPairing 2 (y.toAdd : Character)).toNat *
          v 2 ^ rayPairing 3 (y.toAdd : Character))
    simp only [map_add, Int.toNat_add hx₀ hy₀, Int.toNat_add hx₂ hy₂, pow_add, zpow_add₀ hv]
    ring

private def exceptionalWallOverlapEvaluation (v : V) (hv : v 2 ≠ 0) : ChartRing ℂ S →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (exceptionalWallOverlapMonomial v hv) (fun _ _ => mul_comm _ _)

private theorem exceptionalWallOverlapEvaluation_single (v : V) (hv : v 2 ≠ 0)
    (m : characterMonoid S) (c : ℂ) :
    exceptionalWallOverlapEvaluation v hv (AddMonoidAlgebra.single m c) =
      c * (v 0 ^ (rayPairing 0 (m : Character)).toNat * v 1 ^ (rayPairing 2 (m : Character)).toNat *
        v 2 ^ rayPairing 3 (m : Character)) :=
  AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ) (exceptionalWallOverlapMonomial v hv)
    (fun _ _ => mul_comm _ _) m c

private def exceptionalWallChartCoordinates (v : V) (i : MaximalChart) : V :=
  if i = 4 then v else toricExceptionalWallTransition v

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalWallOverlapEvaluation_comp (v : V) (hv : v 2 ≠ 0)
    (i : MaximalChart) (hi : i = 4 ∨ i = 5) (h : S ⊆ chartFacets i) :
    (exceptionalWallOverlapEvaluation v hv).comp (restrictChartRing ℂ h).toRingHom =
      (MvPolynomial.aeval (exceptionalWallChartCoordinates v i)).toRingHom.comp
        (maximalChartRingEquiv ℂ i).toRingHom := by
  let e := maximalChartRingEquiv ℂ i
  let R := (exceptionalWallOverlapEvaluation v hv).comp (restrictChartRing ℂ h).toRingHom
  let A : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (exceptionalWallChartCoordinates v i)).toRingHom
  have hEval : R.comp e.symm.toRingHom = A := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change exceptionalWallOverlapEvaluation v hv (restrictChartRing ℂ h (e.symm (algebraMap ℂ _ c))) =
        MvPolynomial.aeval (exceptionalWallChartCoordinates v i) (MvPolynomial.C c)
      rw [e.symm.commutes, AlgHom.commutes, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
      change exceptionalWallOverlapEvaluation v hv (AddMonoidAlgebra.single 0 c) = c
      rw [exceptionalWallOverlapEvaluation_single]
      simp
    · intro k
      have hk : e.symm (MvPolynomial.X k) = chartCoordinateMonomial ℂ i k := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact (maximalChartRingEquiv_coordinateMonomial ℂ i k).symm
      change exceptionalWallOverlapEvaluation v hv (restrictChartRing ℂ h (e.symm (MvPolynomial.X k))) =
        MvPolynomial.aeval (exceptionalWallChartCoordinates v i) (MvPolynomial.X k)
      rw [hk, chartCoordinateMonomial, restrictChartRing_single, exceptionalWallOverlapEvaluation_single,
        MvPolynomial.aeval_X]
      change 1 * (v 0 ^ (rayPairing 0 (dualCharacter i k)).toNat * v 1 ^ (rayPairing 2 (dualCharacter i k)).toNat *
        v 2 ^ rayPairing 3 (dualCharacter i k)) = exceptionalWallChartCoordinates v i k
      rcases hi with rfl | rfl
      · have h₀ : rayPairing 0 (dualCharacter 4 k) = (![1, 0, 0] : Fin 3 → ℤ) k := by fin_cases k <;> decide
        have h₂ : rayPairing 2 (dualCharacter 4 k) = (![0, 1, 0] : Fin 3 → ℤ) k := by fin_cases k <;> decide
        have h₃ : rayPairing 3 (dualCharacter 4 k) = (![0, 0, 1] : Fin 3 → ℤ) k := by fin_cases k <;> decide
        rw [h₀, h₂, h₃]
        fin_cases k <;> norm_num [exceptionalWallChartCoordinates]
      · have h₀ : rayPairing 0 (dualCharacter 5 k) = (![1, 0, 0] : Fin 3 → ℤ) k := by fin_cases k <;> decide
        have h₂ : rayPairing 2 (dualCharacter 5 k) = (![0, 1, 0] : Fin 3 → ℤ) k := by fin_cases k <;> decide
        have h₃ : rayPairing 3 (dualCharacter 5 k) = (![2, -1, -1] : Fin 3 → ℤ) k := by fin_cases k <;> decide
        rw [h₀, h₂, h₃]
        fin_cases k <;> norm_num [exceptionalWallChartCoordinates, toricExceptionalWallTransition, zpow_neg_one]
  apply RingHom.ext
  intro t
  have hAt := DFunLike.congr_fun hEval (e t)
  change R (e.symm (e t)) = A (e t) at hAt
  change R t = A (e t)
  simpa only [e.symm_apply_apply] using hAt

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalWall_schemePoint_eq_overlap (v : V) (hv : v 2 ≠ 0)
    (i : MaximalChart) (hi : i = 4 ∨ i = 5) (h : S ⊆ chartFacets i) :
    complexAffinePoint (exceptionalWallChartCoordinates v i) ≫ hBranchPolynomialChart ℂ i =
      Spec.map (CommRingCat.ofHom (exceptionalWallOverlapEvaluation v hv)) ≫ toricFaceInclusion ℂ (overlapFace 4 5) := by
  rw [← faceMap_comp_maximalChartInclusion ℂ (overlapFace 4 5) i h]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (exceptionalWallChartCoordinates v i)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (maximalChartRingEquiv ℂ i).toRingHom) ≫ maximalChartInclusion ℂ i =
    Spec.map (CommRingCat.ofHom (exceptionalWallOverlapEvaluation v hv)) ≫
      Spec.map (CommRingCat.ofHom (restrictChartRing ℂ h).toRingHom) ≫ maximalChartInclusion ℂ i
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, exceptionalWallOverlapEvaluation_comp v hv i hi h]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional-wall transition agrees with the actual ordinary toric
chart transition on the overlap where the axis coordinate is nonzero. -/
theorem toricExceptionalWallTransition_vertexMap (v : V) (hv : v 2 ≠ 0) :
    toricComplexVertexMap 4 v = toricComplexVertexMap 5 (toricExceptionalWallTransition v) := by
  have hA := exceptionalWall_schemePoint_eq_overlap v hv 4 (.inl rfl) Finset.inter_subset_left
  have hB := exceptionalWall_schemePoint_eq_overlap v hv 5 (.inr rfl) Finset.inter_subset_right
  have h : complexAffinePoint v ≫ hBranchPolynomialChart ℂ 4 =
      complexAffinePoint (toricExceptionalWallTransition v) ≫ hBranchPolynomialChart ℂ 5 := by
    simpa [exceptionalWallChartCoordinates] using hA.trans hB.symm
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
  apply Subtype.ext
  change complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap 4 v).val =
    complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap 5 (toricExceptionalWallTransition v)).val
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint]
  exact congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ toricScheme ℂ => f ≫ toricProjectiveEmbedding ℂ) h

end

end Uniruledness.AbelianCover
