import Uniruledness.AbelianCover.KahlerVolumeWedge
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Kähler wedge traces of forms pulled back from the first factor
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix
open scoped BigOperators

noncomputable section

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [Fintype I] [DecidableEq I]

private abbrev TwoForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V [⋀^Fin 2]→L[ℝ] ℝ

/-- The coefficient of the mixed wedge is the sum of the values of
the two-form on the unit complex planes. -/
theorem coordinateWedgeTwo_eq_planeTrace [Nonempty I] (k : ℕ) (hDim : Fintype.card I = k + 1)
    (b : Module.Basis (I × Fin 2) ℝ E) (η ρ : TwoForm E)
    (hDiag : ∀ i, η ![b (i, 0), b (i, 1)] = 1)
    (hCross : ∀ u v : I × Fin 2, u.1 ≠ v.1 → η ![b u, b v] = 0) :
    (k + 1) • coordinateWedgeTwo ρ (coordinateTwoFormPower η k) =
      (∑ i, ρ ![b (i, 0), b (i, 1)]) • coordinateTwoFormPower η (k + 1) := by
  classical
  let R := Matrix.diagonal (fun (i : I × Fin 2) => ρ ![b (i.1, 0), b (i.1, 1)])
  have hTrace : R.trace / 2 = ∑ i, ρ ![b (i, 0), b (i, 1)] := by
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    rw [Finset.sum_add_distrib]
    ring
  have h := kahlerCoordinateScalar_wedge_identity_of_basis k hDim b η ρ R
    (fun i => by simp [R]) hDiag hCross (fun i => by simp [R])
  rwa [hTrace] at h

private theorem twoForm_zero_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : TwoForm X) (v : X) : η ![0, v] = 0 :=
  η.toAlternatingMap.map_coord_zero (m := ![0, v]) 0 rfl

private theorem twoForm_zero_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : TwoForm X) (v : X) : η ![v, 0] = 0 :=
  η.toAlternatingMap.map_coord_zero (m := ![v, 0]) 1 rfl

private theorem twoForm_pullback_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : TwoForm Y) (L : X →L[ℝ] Y) (u v : X) :
    (a.compContinuousLinearMap L) ![u, v] = a ![L u, L v] := by
  change a (L ∘ ![u, v]) = _
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The mixed wedge against a two-form pulled back from the left retains
the same trace coefficient as the mixed wedge on the left alone. -/
theorem productKahlerWedge_trace_fst {k m : ℕ}
    (b : Module.Basis (Fin (k + 1) × Fin 2) ℝ E) (d : Module.Basis (Fin m × Fin 2) ℝ F)
    (η ρ : TwoForm E) (ξ : TwoForm F) (s : ℝ)
    (hDiag : ∀ i, η ![b (i, 0), b (i, 1)] = 1)
    (hCross : ∀ u v : Fin (k + 1) × Fin 2, u.1 ≠ v.1 → η ![b u, b v] = 0)
    (hDiag' : ∀ i, ξ ![d (i, 0), d (i, 1)] = 1)
    (hCross' : ∀ u v : Fin m × Fin 2, u.1 ≠ v.1 → ξ ![d u, d v] = 0)
    (hS : (k + 1) • coordinateWedgeTwo ρ (coordinateTwoFormPower η k) =
      s • coordinateTwoFormPower η (k + 1)) :
    let ω := η.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) +
      ξ.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)
    let R := ρ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F)
    (k + m + 1) • coordinateWedgeTwo R (coordinateTwoFormPower ω (k + m)) =
      s • coordinateTwoFormPower ω (k + m + 1) := by
  classical
  intro ω R
  let Q := (b.prod d).reindex (Equiv.sumProdDistrib (Fin (k + 1)) (Fin m) (Fin 2)).symm
  have hL (i : Fin (k + 1)) (j : Fin 2) :
      Q (Sum.inl i, j) = (b (i, j), 0) := by
    rw [show Q (Sum.inl i, j) = b.prod d (Sum.inl (i, j)) from
      Module.Basis.reindex_apply _ _ _]
    exact Prod.ext (b.prod_apply_inl_fst d _) (b.prod_apply_inl_snd d _)
  have hR (i : Fin m) (j : Fin 2) :
      Q (Sum.inr i, j) = (0, d (i, j)) := by
    rw [show Q (Sum.inr i, j) = b.prod d (Sum.inr (i, j)) from
      Module.Basis.reindex_apply _ _ _]
    exact Prod.ext (b.prod_apply_inr_fst d _) (b.prod_apply_inr_snd d _)
  have hω (u v : E × F) : ω ![u, v] = η ![u.1, v.1] + ξ ![u.2, v.2] := by
    simp only [ω, ContinuousAlternatingMap.add_apply, twoForm_pullback_apply]
    rfl
  have hρ (u v : E × F) : R ![u, v] = ρ ![u.1, v.1] :=
    twoForm_pullback_apply ρ (ContinuousLinearMap.fst ℝ E F) u v
  have hDiagQ (i : Fin (k + 1) ⊕ Fin m) : ω ![Q (i, 0), Q (i, 1)] = 1 := by
    cases i <;> simp [hω, hL, hR, hDiag, hDiag', twoForm_zero_left]
  have hCrossQ (u v : (Fin (k + 1) ⊕ Fin m) × Fin 2) (h : u.1 ≠ v.1) :
      ω ![Q u, Q v] = 0 := by
    obtain ⟨i, a⟩ := u
    obtain ⟨j, e⟩ := v
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hij : i ≠ j := fun hv => h (congrArg Sum.inl hv)
        rw [hω, hL, hL, twoForm_zero_left, add_zero]
        exact hCross (i, a) (j, e) hij
      | inr j => simp only [hω, hL, hR, twoForm_zero_left, twoForm_zero_right, add_zero]
    | inr i =>
      cases j with
      | inl j => simp only [hω, hL, hR, twoForm_zero_left, twoForm_zero_right, add_zero]
      | inr j =>
        have hij : i ≠ j := fun hv => h (congrArg Sum.inr hv)
        rw [hω, hR, hR, twoForm_zero_left, zero_add]
        exact hCross' (i, a) (j, e) hij
  have hTrace : (∑ i, R ![Q (i, 0), Q (i, 1)]) = ∑ i, ρ ![b (i, 0), b (i, 1)] := by
    rw [Fintype.sum_sum_type]
    simp [hρ, hL, hR, twoForm_zero_left]
  have hBase := coordinateWedgeTwo_eq_planeTrace k (Fintype.card_fin (k + 1)) b η ρ hDiag hCross
  have hBaseVol := coordinateTwoFormPower_ne_zero_of_plane_basis b η hDiag hCross
  have hs : (∑ i, ρ ![b (i, 0), b (i, 1)]) = s :=
    smul_left_injective ℝ hBaseVol (hBase.symm.trans hS)
  have hDim : Fintype.card (Fin (k + 1) ⊕ Fin m) = k + m + 1 := by
    simp [Nat.add_right_comm]
  have h := coordinateWedgeTwo_eq_planeTrace (k + m) hDim Q ω R hDiagQ hCrossQ
  rwa [hTrace, hs] at h

end

end Uniruledness.AbelianCover
