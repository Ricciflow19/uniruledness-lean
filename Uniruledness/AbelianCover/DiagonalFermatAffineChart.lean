import Uniruledness.AbelianCover.FermatAffineIntegral

/-!
# Diagonal cubic charts after adjoining the three cube roots
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private abbrev P := MvPolynomial (Fin 3) K

/-- The chart with last coordinate one of a diagonal cubic surface. -/
def diagonalCubicAffineEquation (c : Fin 4 → K) : P (K := K) :=
  (∑ i : Fin 3, MvPolynomial.C (c i.castSucc) * MvPolynomial.X i ^ 3) + MvPolynomial.C (c 3)

abbrev DiagonalCubicAffineChart (c : Fin 4 → K) :=
  P (K := K) ⧸ Ideal.span ({diagonalCubicAffineEquation c} : Set (P (K := K)))

/-- Evaluate the affine diagonal cubic coordinate ring at a point. -/
def diagonalCubicAffineChartEvaluation (c : Fin 4 → K) (r : Fin 3 → K)
    (hr : (∑ i : Fin 3, c i.castSucc * r i ^ 3) + c 3 = 0) : DiagonalCubicAffineChart c →ₐ[K] K := by
  let e : P (K := K) →ₐ[K] K := MvPolynomial.aeval r
  have h : e (diagonalCubicAffineEquation c) = 0 := by
    simpa [e, diagonalCubicAffineEquation] using hr
  have hI : Ideal.span {diagonalCubicAffineEquation c} ≤ RingHom.ker e.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr h
  exact Ideal.Quotient.liftₐ _ e (fun p hp => RingHom.mem_ker.mp (hI hp))

theorem diagonalCubicAffineChartEvaluation_coordinate (c : Fin 4 → K) (r : Fin 3 → K)
    (hr : (∑ i : Fin 3, c i.castSucc * r i ^ 3) + c 3 = 0) (i : Fin 3) :
    diagonalCubicAffineChartEvaluation c r hr (Ideal.Quotient.mk _ (MvPolynomial.X i)) = r i := by
  change MvPolynomial.aeval r (MvPolynomial.X i) = r i
  exact MvPolynomial.aeval_X r i

private def scaleVariable (a : Fin 3 → K) : P (K := K) →ₐ[K] P (K := K) :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) * MvPolynomial.X i)

private def scaleVariableEquiv (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0) :
    P (K := K) ≃ₐ[K] P (K := K) := by
  let f := scaleVariable a
  let g := scaleVariable (fun i => (a i)⁻¹)
  have h₁ : f.comp g = AlgHom.id K (P (K := K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change scaleVariable a (scaleVariable (fun j => (a j)⁻¹) (MvPolynomial.X i)) = MvPolynomial.X i
    simp only [scaleVariable, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (ha i), map_one, one_mul]
  have h₂ : g.comp f = AlgHom.id K (P (K := K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change scaleVariable (fun j => (a j)⁻¹) (scaleVariable a (MvPolynomial.X i)) = MvPolynomial.X i
    simp only [scaleVariable, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ha i), map_one, one_mul]
  exact AlgEquiv.ofAlgHom f g h₁ h₂

set_option maxHeartbeats 3000000 in
/-- Multiplying the three affine coordinates by the respective cube
roots identifies the Fermat chart with the diagonal chart. -/
def diagonalCubicAffineChartEquiv (c : Fin 4 → K) (hc : c 3 ≠ 0)
    (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0) (hCube : ∀ i, a i ^ 3 * c 3 = c i.castSucc) :
    FermatAffineChart (K := K) ≃ₐ[K] DiagonalCubicAffineChart c := by
  let e := scaleVariableEquiv a ha
  have hF : e (fermatAffineEquation (K := K)) * MvPolynomial.C (c 3) = diagonalCubicAffineEquation c := by
    change scaleVariable a (fermatAffineEquation (K := K)) * MvPolynomial.C (c 3) = _
    simp only [fermatAffineEquation, map_add, map_one, map_sum, map_pow, scaleVariable, MvPolynomial.aeval_X,
      diagonalCubicAffineEquation, add_mul, Finset.sum_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, mul_right_comm, ← map_pow, ← map_mul, hCube]
  have hI : Ideal.span ({diagonalCubicAffineEquation c} : Set (P (K := K))) =
      Ideal.map e.toRingHom (Ideal.span {fermatAffineEquation (K := K)}) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {diagonalCubicAffineEquation c} = Ideal.span {e (fermatAffineEquation (K := K))}
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, ← hF, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have h : e (fermatAffineEquation (K := K)) =
          MvPolynomial.C (c 3)⁻¹ * diagonalCubicAffineEquation c := by
        rw [← hF, mul_comm (e _), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [h]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  exact Ideal.quotientEquivAlg _ _ e hI

theorem diagonalCubicAffineChart_isDomain (c : Fin 4 → K) (hc : c 3 ≠ 0)
    (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0) (hCube : ∀ i, a i ^ 3 * c 3 = c i.castSucc) :
    IsDomain (DiagonalCubicAffineChart c) := by
  let e := diagonalCubicAffineChartEquiv c hc a ha hCube
  exact Function.Injective.isDomain e.symm.toRingHom e.symm.injective

end

end Uniruledness.AbelianCover
