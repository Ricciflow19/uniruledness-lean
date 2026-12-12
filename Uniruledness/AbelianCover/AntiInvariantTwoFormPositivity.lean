import Uniruledness.AbelianCover.CoordinateWedgeSquareDifference
import Uniruledness.AbelianCover.KahlerVolumeWedge
import Uniruledness.AbelianCover.ThreePlaneWedgeEvaluation

/-!
# Positivity of the square of an anti-invariant real two-form
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private abbrev TwoForm := E [⋀^Fin 2]→L[ℝ] ℝ

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem twoForm_neg_right (ψ : TwoForm (E := E)) (u v : E) :
    ψ ![u, -v] = -ψ ![u, v] := by
  have h₁ : Function.update (![u, v] : Fin 2 → E) 1 (-v) = ![u, -v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h₂ : Function.update (![u, v] : Fin 2 → E) 1 v = ![u, v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h := ψ.toAlternatingMap.map_update_neg (![u, v]) 1 v
  rw [h₁, h₂] at h
  exact h

private theorem antiInvariantTwoForm_rotate_one (ψ : TwoForm (E := E))
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v]) (u v : E) :
    ψ ![I • u, v] = ψ ![u, I • v] := by
  have h := hψ u (I • v)
  rw [← mul_smul, I_mul_I, neg_one_smul, twoForm_neg_right, neg_inj] at h
  exact h

private theorem antiInvariantTwoForm_plane (ψ : TwoForm (E := E))
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v]) (u : E) :
    ψ ![u, I • u] = 0 := by
  have h := antiInvariantTwoForm_rotate_one ψ hψ u u
  rw [coordinateTwoForm_apply_flip ψ u (I • u)] at h
  linarith

/-- On two ordered complex planes the square of an anti-invariant form
is twice the sum of the two squared cross coefficients. -/
theorem antiInvariantTwoForm_square_twoPlanes (ψ : TwoForm (E := E))
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v]) (u v : E) :
    coordinateTwoFormPower ψ 2 ![u, I • u, v, I • v] =
      2 * (ψ ![u, v] ^ 2 + ψ ![u, I • v] ^ 2) := by
  rw [coordinateTwoFormPower_two_apply]
  change 2 * (ψ ![u, I • u] * ψ ![v, I • v] - ψ ![u, v] * ψ ![I • u, I • v] +
    ψ ![u, I • v] * ψ ![I • u, v]) = _
  rw [antiInvariantTwoForm_plane ψ hψ u, hψ u v, antiInvariantTwoForm_rotate_one ψ hψ u v]
  ring

private def threePlaneFrame (u : Fin 3 → E) : Fin 6 → E :=
  ![u 0, I • u 0, u 1, I • u 1, u 2, I • u 2]

set_option maxHeartbeats 4600000 in
/-- The wedge of the square of an anti-invariant form and a Hermitian
area form is the sum of the squared cross coefficients in a unitary frame. -/
theorem antiInvariantTwoForm_square_wedge_threePlanes [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 3 × Fin 2) ℝ E) (ψ ω : TwoForm (E := E))
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v])
    (hJ : ∀ i, b (i, 1) = I • b (i, 0))
    (hDiag : ∀ i, ω ![b (i, 0), b (i, 1)] = 1)
    (hCross : ∀ p q : Fin 3 × Fin 2, p.1 ≠ q.1 → ω ![b p, b q] = 0) :
    let u (i : Fin 3) := b (i, 0)
    coordinateWedgeTwo ω (coordinateTwoFormPower ψ 2) (threePlaneFrame u) =
      2 * ((ψ ![u 0, u 1] ^ 2 + ψ ![u 0, I • u 1] ^ 2) +
           (ψ ![u 0, u 2] ^ 2 + ψ ![u 0, I • u 2] ^ 2) +
           (ψ ![u 1, u 2] ^ 2 + ψ ![u 1, I • u 2] ^ 2)) := by
  let u (i : Fin 3) := b (i, 0)
  let v := threePlaneFrame u
  have hω (i j : Fin 5) (hij : i ≤ j) :
      ω ![v i.castSucc, v j.succ] = if i = j ∧ (i = 0 ∨ i = 2 ∨ i = 4) then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij <;>
      norm_num [v, threePlaneFrame, u, ← hJ, hDiag, hCross]
  change coordinateWedgeTwo ω (coordinateTwoFormPower ψ 2) v = _
  rw [coordinateWedgeTwo_apply_three_planes ω _ v hω]
  change coordinateTwoFormPower ψ 2 ![u 1, I • u 1, u 2, I • u 2] +
    coordinateTwoFormPower ψ 2 ![u 0, I • u 0, u 2, I • u 2] +
    coordinateTwoFormPower ψ 2 ![u 0, I • u 0, u 1, I • u 1] = _
  rw [antiInvariantTwoForm_square_twoPlanes ψ hψ, antiInvariantTwoForm_square_twoPlanes ψ hψ,
    antiInvariantTwoForm_square_twoPlanes ψ hψ]
  ring


set_option maxHeartbeats 6500000 in
private theorem antiInvariantTwoForm_eq_zero_of_cross [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 3 × Fin 2) ℝ E) (ψ : TwoForm (E := E))
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v])
    (hJ : ∀ i, b (i, 1) = I • b (i, 0))
    (hCross : ∀ i j : Fin 3, i < j →
      ψ ![b (i, 0), b (j, 0)] = 0 ∧ ψ ![b (i, 0), I • b (j, 0)] = 0) :
    ψ = 0 := by
  have h0 (i j : Fin 3) : ψ ![b (i, 0), b (j, 0)] = 0 ∧
      ψ ![b (i, 0), I • b (j, 0)] = 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hCross i j h
    · refine ⟨?_, antiInvariantTwoForm_plane ψ hψ _⟩
      have h := coordinateTwoForm_apply_flip ψ (b (i, 0)) (b (i, 0))
      linarith
    · obtain ⟨h₁, h₂⟩ := hCross j i h
      constructor
      · rw [coordinateTwoForm_apply_flip ψ (b (j, 0)) (b (i, 0)), h₁, neg_zero]
      · rw [coordinateTwoForm_apply_flip ψ (I • b (j, 0)) (b (i, 0)),
          antiInvariantTwoForm_rotate_one ψ hψ, h₂, neg_zero]
  have hAll (p q : Fin 3 × Fin 2) : ψ ![b p, b q] = 0 := by
    rcases p with ⟨i, p⟩
    rcases q with ⟨j, q⟩
    fin_cases p <;> fin_cases q
    · exact (h0 i j).1
    · change ψ ![b (i, 0), b (j, 1)] = 0
      rw [hJ]; exact (h0 i j).2
    · change ψ ![b (i, 1), b (j, 0)] = 0
      rw [hJ, antiInvariantTwoForm_rotate_one ψ hψ]; exact (h0 i j).2
    · change ψ ![b (i, 1), b (j, 1)] = 0
      rw [hJ, hJ, hψ, (h0 i j).1, neg_zero]
  rw [coordinateTwoForm_eq_basis_sum b ψ]
  simp only [hAll, zero_div, zero_smul, Finset.sum_const_zero]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4096 in
set_option linter.constructorNameAsVariable false in
/-- The square of a nonzero anti-invariant real two-form paired with a
Hermitian area form has positive top coefficient in a positive basis. -/
theorem antiInvariantTwoForm_square_wedge_pos [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 3 × Fin 2) ℝ E) (b₀ : Module.Basis (Fin 6) ℝ E)
    (ψ ω : TwoForm (E := E)) (hψ₀ : ψ ≠ 0)
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v])
    (hJ : ∀ i, b (i, 1) = I • b (i, 0))
    (hDiag : ∀ i, ω ![b (i, 0), b (i, 1)] = 1)
    (hCross : ∀ p q : Fin 3 × Fin 2, p.1 ≠ q.1 → ω ![b p, b q] = 0)
    (hVolume : 0 < coordinateTwoFormPower ω 3 b₀) :
    0 < coordinateWedgeTwo ω (coordinateTwoFormPower ψ 2) b₀ := by
  let W := coordinateWedgeTwo ω (coordinateTwoFormPower ψ 2)
  let Ω := coordinateTwoFormPower ω 3
  let u (i : Fin 3) := b (i, 0)
  let v := threePlaneFrame u
  have hCoef := antiInvariantTwoForm_square_wedge_threePlanes b ψ ω hψ hJ hDiag hCross
  change W v = 2 * ((ψ ![u 0, u 1] ^ 2 + ψ ![u 0, I • u 1] ^ 2) +
    (ψ ![u 0, u 2] ^ 2 + ψ ![u 0, I • u 2] ^ 2) +
    (ψ ![u 1, u 2] ^ 2 + ψ ![u 1, I • u 2] ^ 2)) at hCoef
  have hPos : 0 < W v := by
    apply lt_of_le_of_ne
    · rw [hCoef]
      positivity
    · intro h
      apply hψ₀
      apply antiInvariantTwoForm_eq_zero_of_cross b ψ hψ hJ
      intro i j hij
      have hz := hCoef.symm.trans h.symm
      have h01 := sq_nonneg (ψ ![u 0, u 1])
      have h01' := sq_nonneg (ψ ![u 0, I • u 1])
      have h02 := sq_nonneg (ψ ![u 0, u 2])
      have h02' := sq_nonneg (ψ ![u 0, I • u 2])
      have h12 := sq_nonneg (ψ ![u 1, u 2])
      have h12' := sq_nonneg (ψ ![u 1, I • u 2])
      have hZ01 : ψ ![u 0, u 1] = 0 := sq_eq_zero_iff.mp (by linarith)
      have hZ01' : ψ ![u 0, I • u 1] = 0 := sq_eq_zero_iff.mp (by linarith)
      have hZ02 : ψ ![u 0, u 2] = 0 := sq_eq_zero_iff.mp (by linarith)
      have hZ02' : ψ ![u 0, I • u 2] = 0 := sq_eq_zero_iff.mp (by linarith)
      have hZ12 : ψ ![u 1, u 2] = 0 := sq_eq_zero_iff.mp (by linarith)
      have hZ12' : ψ ![u 1, I • u 2] = 0 := sq_eq_zero_iff.mp (by linarith)
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
      · exact ⟨hZ01, hZ01'⟩
      · exact ⟨hZ02, hZ02'⟩
      · exact ⟨hZ12, hZ12'⟩
  have hFrame : v = planeOrderedFrame (fun i a => b (i, a)) := by
    funext i
    fin_cases i <;> simp [v, threePlaneFrame, u, planeOrderedFrame, hJ]
  have hΩ : 0 < Ω v := by
    rw [hFrame, coordinateTwoFormPower_apply_of_plane_basis b ω hDiag hCross]
    positivity
  have hDet (F : E [⋀^Fin 6]→L[ℝ] ℝ) : F v = F b₀ * b₀.det v := by
    have h := congrArg (fun f : E [⋀^Fin 6]→ₗ[ℝ] ℝ => f v)
      (AlternatingMap.eq_smul_basis_det b₀ F.toAlternatingMap)
    exact h
  have hVolume₀ : 0 < Ω b₀ := hVolume
  have hSign : 0 < b₀.det v := by
    rw [hDet Ω] at hΩ
    by_contra! hn
    have hNonpos : Ω b₀ * b₀.det v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hVolume₀.le hn
    exact hΩ.not_ge hNonpos
  rw [hDet W] at hPos
  change 0 < W b₀
  by_contra! hn
  have hNonpos : W b₀ * b₀.det v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hSign.le
  exact hPos.not_ge hNonpos

end

end Uniruledness.AbelianCover
